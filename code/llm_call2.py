"""Model-call layer used for the readings of the benchmark (Vertex AI: Claude models, Gemini models, and gpt-oss through the
OpenAI-compatible endpoint). No sampling parameters are sent. Every call is metered into a JSONL ledger under PR2_ROOT and refused
once the ledger total reaches the cap in PR2_ROOT/ledger/cap_usd.txt (re-read on every call). Set PR_GCP_PROJECT to your cloud project.
Prices are list prices where known; entries marked ESTIMATE are guesses, so ledger amounts for those models are estimates.

call(model, system, user, *, effort='high', max_tokens=32000, tag='') -> dict with keys
    text, thinking (summary if any), usage {in, out, think, cache_read, cache_write}, usd, sec, stop, model, error
"""
import json, os, threading, time, random, uuid
import requests
import google.auth, google.auth.transport.requests

PROJECT = os.environ.get('PR_GCP_PROJECT', '')   # your Google Cloud project (Vertex AI)
ROOT = os.environ.get('PR2_ROOT', '/opt/study/l2')   # own ledger and cap
LEDGER = os.path.join(ROOT, 'ledger', 'ledger.jsonl')
CAP_FILE = os.path.join(ROOT, 'ledger', 'cap_usd.txt')

# USD per MTok: (input, output, cache_read, cache_write_5m). Gemini/gpt-oss: output price applies to thinking too.
# Claude = Anthropic list prices (2026-10-06); Gemini 2.5 = Vertex list; Gemini 3.x and 4 = ESTIMATES (flagged).
PRICES = {
    'claude-opus-5-5': (4.00, 20.00, 0.20, 5.00),
    'claude-opus-5-6': (4.00, 20.00, 0.20, 5.00),
    'claude-sonnet-5-6': (2.00, 10.00, 0.10, 2.50),
    'claude-fable-5-2': (8.00, 40.00, 0.20, 10.00),
    'claude-sonnet-5-5': (2.00, 10.00, 0.20, 2.50),
    'claude-haiku-5-5': (0.10, 0.50, 0.01, 0.125),
    'claude-opus-4-6': (5.00, 25.00, 0.50, 6.25),
    'claude-sonnet-4-6': (3.00, 15.00, 0.30, 3.75),
    'claude-haiku-4-5': (1.00, 5.00, 0.10, 1.25),
    'gemini-4-argon': (4.00, 20.00, 0.40, 0.0),          # estimate (argon-proxy README)
    'gemini-3.1-pro-preview': (2.00, 12.00, 0.20, 0.0),  # estimate
    'gemini-3-flash-preview': (0.50, 3.00, 0.05, 0.0),
    'gemini-2.5-pro': (1.25, 10.00, 0.125, 0.0),
    'gemini-2.5-flash': (0.30, 2.50, 0.03, 0.0),
    'openai/gpt-oss-120b-maas': (0.15, 0.60, 0.015, 0.0),
    'gemini-4-carbon': (4.00, 20.00, 0.40, 0.0),         # ESTIMATE (stage three): no list price known; priced like gemini-4-argon
    'gemini-3.8-flash': (0.50, 3.00, 0.05, 0.0),         # ESTIMATE (stage three): no list price known; priced like gemini-3-flash-preview
}
CONCURRENCY = {'claude-opus-5-6': 8, 'claude-sonnet-5-6': 8, 'claude-fable-5-2': int(os.environ.get('PR2_FABLE_CONC', '8')), 'gemini-4-argon': 6, 'claude-opus-5-5': 10, 'claude-opus-4-6': 6}
DEFAULT_CONC = 8

_lock = threading.Lock()
_sems = {}
_clients = {}
_cred = {'c': None, 'exp': 0}


class BudgetExceeded(RuntimeError):
    pass


def _sem(model):
    with _lock:
        if model not in _sems:
            _sems[model] = threading.Semaphore(CONCURRENCY.get(model, DEFAULT_CONC))
        return _sems[model]


def ledger_total():
    tot = 0.0
    if os.path.exists(LEDGER):
        with open(LEDGER) as f:
            for line in f:
                try: tot += json.loads(line).get('usd', 0) or 0
                except Exception: pass
    return tot


_total_cache = {'t': None}


def _check_cap():
    cap = float(open(CAP_FILE).read().split()[0])
    with _lock:
        if _total_cache['t'] is None:
            _total_cache['t'] = ledger_total()
        if _total_cache['t'] >= cap:
            raise BudgetExceeded(f'ledger {_total_cache["t"]:.2f} >= cap {cap:.2f}')


def _record(rec):
    with _lock:
        os.makedirs(os.path.dirname(LEDGER), exist_ok=True)
        with open(LEDGER, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        if _total_cache['t'] is not None:
            _total_cache['t'] += rec.get('usd', 0) or 0


def usd(model, u):
    p = PRICES.get(model, (5.0, 25.0, 0.5, 6.25))
    inp = u.get('in', 0) or 0; out = (u.get('out', 0) or 0) + (u.get('think', 0) or 0)
    if model.startswith('claude-haiku-5-5') and inp + (u.get('cache_read') or 0) + (u.get('cache_write') or 0) > 100_000:
        p = (0.50, 2.50, 0.05, 0.625)
    return (inp * p[0] + out * p[1] + (u.get('cache_read') or 0) * p[2] + (u.get('cache_write') or 0) * p[3]) / 1e6


def _token():
    import datetime
    with _lock:
        c = _cred['c']
        need = c is None or c.token is None or c.expiry is None or \
            (c.expiry - datetime.datetime.utcnow()).total_seconds() < 300
        if need:
            if c is None:
                c, _ = google.auth.default(scopes=['https://www.googleapis.com/auth/cloud-platform'])
            c.refresh(google.auth.transport.requests.Request())
            _cred['c'] = c
        return _cred['c'].token


def _claude_client():
    from anthropic import AnthropicVertex
    with _lock:
        if 'claude' not in _clients:
            _clients['claude'] = AnthropicVertex(project_id=PROJECT, region=os.environ.get('PR2_CLAUDE_REGION', 'global'), max_retries=0, timeout=1800)
        return _clients['claude']


def _gemini_client():
    from google import genai
    with _lock:
        if 'gemini' not in _clients:
            _clients['gemini'] = genai.Client(vertexai=True, project=PROJECT, location='global')
        return _clients['gemini']


def _call_claude(model, system, user, effort, max_tokens):
    cl = _claude_client()
    kw = dict(model=model, max_tokens=max_tokens, system=system, messages=[{'role': 'user', 'content': user}])
    if model == 'claude-haiku-4-5':
        kw['thinking'] = {'type': 'enabled', 'budget_tokens': min(16000, max_tokens - 4000)}
    else:
        kw['thinking'] = {'type': 'adaptive', 'display': 'summarized'}
        eff = effort
        if model.endswith('4-6') and eff == 'xhigh': eff = 'high'
        kw['output_config'] = {'effort': eff}
    if max_tokens > 64000 and 'haiku' not in model:
        with cl.with_options(timeout=5400).messages.stream(**kw) as s:
            r = s.get_final_message()
    else:
        r = cl.messages.create(**kw)   # non-streaming; client timeout 1800 s is explicit, so the SDK allows long outputs
    text = ''.join(b.text for b in r.content if b.type == 'text')
    think = '\n'.join(getattr(b, 'thinking', '') or '' for b in r.content if b.type == 'thinking')
    u = r.usage
    usage = {'in': u.input_tokens, 'out': u.output_tokens, 'think': 0,
             'cache_read': getattr(u, 'cache_read_input_tokens', 0) or 0,
             'cache_write': getattr(u, 'cache_creation_input_tokens', 0) or 0}
    return text, think, usage, r.stop_reason


def _call_gemini(model, system, user, effort, max_tokens):
    from google.genai import types
    gc = _gemini_client()
    if model.startswith('gemini-2.5'):
        tc = types.ThinkingConfig(thinking_budget=-1, include_thoughts=True)
    else:
        lvl = {'low': 'LOW', 'medium': 'MEDIUM', 'high': 'HIGH', 'xhigh': 'HIGH', 'max': 'HIGH'}[effort]
        tc = types.ThinkingConfig(thinking_level=lvl, include_thoughts=True)
    cfg = types.GenerateContentConfig(system_instruction=system, max_output_tokens=min(max_tokens, 65536), thinking_config=tc)
    r = gc.models.generate_content(model=model, contents=user, config=cfg)
    text, think = [], []
    cands = r.candidates or []
    if cands and cands[0].content and cands[0].content.parts:
        for p in cands[0].content.parts:
            if not p.text: continue
            (think if getattr(p, 'thought', False) else text).append(p.text)
    um = r.usage_metadata
    usage = {'in': (um.prompt_token_count or 0) - (um.cached_content_token_count or 0) if um else 0,
             'out': (um.candidates_token_count or 0) if um else 0,
             'think': (um.thoughts_token_count or 0) if um else 0,
             'cache_read': (um.cached_content_token_count or 0) if um else 0, 'cache_write': 0}
    stop = str(cands[0].finish_reason) if cands else 'none'
    return ''.join(text), '\n'.join(think), usage, stop


def _call_maas(model, system, user, effort, max_tokens):
    url = f'https://aiplatform.googleapis.com/v1/projects/{PROJECT}/locations/global/endpoints/openapi/chat/completions'
    body = {'model': model, 'max_tokens': min(max_tokens, 32000),
            'messages': [{'role': 'system', 'content': system}, {'role': 'user', 'content': user}],
            'reasoning_effort': {'xhigh': 'high', 'max': 'high'}.get(effort, effort)}
    resp = requests.post(url, json=body, headers={'Authorization': f'Bearer {_token()}'}, timeout=1800)
    if resp.status_code != 200:
        raise RuntimeError(f'HTTP {resp.status_code}: {resp.text[:300]}')
    d = resp.json()
    if isinstance(d, list): d = d[0]
    ch = d['choices'][0]; msg = ch['message']
    u = d.get('usage') or {}
    rt = ((u.get('completion_tokens_details') or {}).get('reasoning_tokens')) or 0
    usage = {'in': u.get('prompt_tokens', 0), 'out': u.get('completion_tokens', 0), 'think': 0,
             'cache_read': 0, 'cache_write': 0, 'reasoning_reported': rt}
    return msg.get('content') or '', msg.get('reasoning_content') or '', usage, ch.get('finish_reason')


def _retryable(e):
    s = f'{type(e).__name__} {e}'
    if 'HTTP 401' in s:
        with _lock:
            if _cred['c'] is not None: _cred['c'].expiry = None
        return True
    return any(k in s for k in ('429', '500', '502', '503', '504', '529', 'RateLimit', 'Overloaded', 'overloaded',
                                'InternalServer', 'Timeout', 'timed out', 'Connection', 'RESOURCE_EXHAUSTED',
                                'UNAVAILABLE', 'DEADLINE', 'RemoteProtocol', 'ServerError'))


def call(model, system, user, *, effort='high', max_tokens=32000, tag='', tries=6):
    _check_cap()
    if model.startswith('claude'): fn = _call_claude
    elif model.startswith('gemini'): fn = _call_gemini
    else: fn = _call_maas
    rec = {'id': uuid.uuid4().hex[:12], 'model': model, 'tag': tag, 'effort': effort, 't0': time.time()}
    out = {'model': model, 'text': '', 'thinking': '', 'usage': {}, 'usd': 0.0, 'stop': None, 'error': None}
    last = None
    with _sem(model):
        for k in range(tries):
            t0 = time.time()
            try:
                text, think, usage, stop = fn(model, system, user, effort, max_tokens)
                out.update(text=text, thinking=think, usage=usage, stop=str(stop), usd=usd(model, usage),
                           sec=round(time.time() - t0, 1), attempts=k + 1)
                last = None
                break
            except Exception as e:  # classified below; non-retryable errors end the loop
                last = e
                if not _retryable(e) or k == tries - 1:
                    break
                time.sleep(min(300, 10 * 2 ** k) * (0.5 + random.random()))
    if last is not None:
        out['error'] = f'{type(last).__name__}: {str(last)[:400]}'
    rec.update(usd=out['usd'], usage=out['usage'], sec=out.get('sec'), stop=out['stop'], error=out['error'])
    _record(rec)
    return out
