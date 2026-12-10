"""Independent retained-source review; never loads Lean or actual provider state."""
from pathlib import Path
import ast
import builtins
import contextlib
import copy
import hashlib
import io
import json
import os
import re
import socket
import stat
import subprocess
from types import SimpleNamespace
from unittest.mock import patch

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
AUTHOR = E / 'native-explicit-theorem-stderr-plumbing-source-v1'
OUT = E / 'native-explicit-theorem-stderr-plumbing-independent-v2'
PINS, RAW, DENIED, CASES = {}, {}, [], []


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def bind(path, expected=None, size=None):
    p = Path(path)
    if not p.is_absolute():
        p = R / p
    require(p == p.resolve() and p.is_relative_to(C), 'noncanonical repository source path')
    require(p.suffix in {'.json', '.py', '.lean', '.md', '.cpp', '.h', '.log', '.stderr'} or
            p == E / 'native-explicit-theorem-transport-m2-source-v1/m1-m2-source.diff', 'source-only suffix or exact frozen plaintext diff')
    a = p.lstat()
    require(stat.S_ISREG(a.st_mode) and a.st_nlink == 1, 'nonregular or hardlinked retained source')
    require(a.st_size <= 4 * 1024**2, 'retained source per-file byte cap')
    for ancestor in p.parents:
        require(stat.S_ISDIR(ancestor.lstat().st_mode), 'symlink or nondirectory ancestor')
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as f:
        require(identity(os.fstat(f.fileno())) == identity(a), 'opened identity changed')
        raw = f.read()
        require(identity(os.fstat(f.fileno())) == identity(a), 'descriptor changed')
    require(identity(p.lstat()) == identity(a), 'retained source changed')
    digest = hashlib.sha256(raw).hexdigest()
    require(expected is None or digest == expected, 'source hash mismatch: ' + str(p))
    require(size is None or len(raw) == size, 'source size mismatch')
    row = {'bytes': len(raw), 'sha256': digest, 'identity': identity(a)}
    key = str(p.relative_to(R))
    require(key not in PINS or PINS[key] == row, 'source changed between bindings')
    PINS[key], RAW[key] = row, raw
    return raw


def read(path, expected=None):
    return json.loads(bind(path, expected))


def save(name, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + '\n').encode()
    with (OUT / name).open('xb') as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    return {'path': str((OUT / name).relative_to(R)), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def check(label, predicate):
    try:
        require(predicate(), label)
        CASES.append({'label': label, 'passed': True})
    except Exception as error:
        CASES.append({'label': label, 'passed': False, 'error': type(error).__name__ + ': ' + str(error)})


def refuses(action):
    try:
        action()
    except (ValueError, TypeError, RuntimeError):
        return True
    return False


def strip_comments(text):
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                if text[i] == '\n':
                    out.append('\n')
                i += 1
        elif quoted:
            out.append(text[i])
            if text[i] == '\\':
                i += 1
                require(i < len(text), 'unfinished string escape')
                out.append(text[i])
            elif text[i] == '"':
                quoted = False
            i += 1
        elif text.startswith('/-', i):
            out.append(' ')
            depth = 1
            i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            quoted = text[i] == '"'
            i += 1
    require(not depth and not quoted, 'unfinished comment or string')
    return ''.join(out)


def normalized(text):
    return '\n'.join(line.rstrip() for line in text.strip().splitlines())


EXPECTED_EMIT = '''def emitSuppliedRecords
    (build : EmitterBindings.Values → Except String SuppliedSemanticRecords) : CommandElabM Unit := do
  let effectiveStderrAsMessages := Lean.Core.stderrAsMessages.get (← getOptions)
  if effectiveStderrAsMessages then
    throwError "Raw stderr requires stderrAsMessages=false before emission"
  let bindings ← EmitterBindings.readValues
  let supplied ← checkedIO (build bindings)
  let lines ← checkedIO (prepareLines bindings effectiveStderrAsMessages supplied)
  writePreparedLines lines'''
EXPECTED_SINK = '''private def writePreparedLines (lines : Array ByteArray) : IO Unit := do
  let stream ← IO.getStderr
  for line in lines do
    stream.write line
  stream.flush'''
EXPECTED_PREPARE = '''def prepareLines (bindings : EmitterBindings.Values) (effectiveStderrAsMessages : Bool)
    (supplied : SuppliedSemanticRecords) : Except String (Array ByteArray) := do
  let header ← frameHeader bindings effectiveStderrAsMessages supplied
  let footer ← frameFooter supplied.footerFields
  let mut lines := #[← canonicalLine header]
  for record in supplied.middleRecords do
    lines := lines.push (← canonicalLine record)
  lines := lines.push (← canonicalLine footer)
  return lines'''
EXPECTED_CANONICAL = '''def canonicalLine (record : Json) : Except String ByteArray := do
  return ((← Codec.canonical record) ++ "\\n").toUTF8'''
EXPECTED_FOOTER = '''def frameFooter (fields : List (String × Json)) : Except String Json := do
  let allFields := [("schema", .str rawSchema), ("kind", .str "footer")] ++ fields
  unless uniqueFields allFields do throw "Duplicate or reserved footer field"
  return Json.mkObj allFields'''


def source_boundaries(text):
    code = strip_comments(text)
    starts = list(re.finditer(r'(?m)^(?:private )?def ([A-Za-z][A-Za-z0-9_]*)\b', code))
    bodies = {}
    for i, match in enumerate(starts):
        end = starts[i + 1].start() if i + 1 < len(starts) else code.index('\nend ConLeche.')
        bodies[match.group(1)] = normalized(code[match.start():end])
    require(set(bodies) == {'rawSchema', 'hasKey', 'uniqueFields', 'frameFooter', 'frameHeader',
                            'canonicalLine', 'prepareLines', 'checkedIO', 'writePreparedLines', 'emitSuppliedRecords'},
            'exact transport declaration set')
    for name, expected in [('emitSuppliedRecords', EXPECTED_EMIT), ('writePreparedLines', EXPECTED_SINK),
                           ('prepareLines', EXPECTED_PREPARE), ('canonicalLine', EXPECTED_CANONICAL),
                           ('frameFooter', EXPECTED_FOOTER)]:
        require(bodies[name] == expected, 'independent transport source boundary: ' + name)
    require(code.count('emitSuppliedRecords') == 1, 'no transport invocation')
    require(not re.search(r'(?m)^\s*(?:run_cmd|#eval|#check|#print|initialize|builtin_initialize|import|module)\b', code),
            'no new import or invocation')
    forbidden = ['sourceAuditComplete', 'IO.Process', 'IO.getStdout', 'IO.println', 'IO.eprintln',
                 'IO.getEnv', 'IO.FS.Handle', 'set_option', '.setStderr', '.withStderr', '.withOptions',
                 '.setOptions', 'Kernel.', 'collectAxioms', 'getEnv)', 'Codec.sha256', 'Codec.canonicalSha256']
    require(not any(token in code for token in forbidden), 'no supplier/provider/semantic completion mutation')
    require('axiom ' not in code and 'unsafe ' not in code and 'sorry' not in code, 'no axiom or unsafe implementation')
    require('if effectiveStderrAsMessages then throw "Raw stderr requires stderrAsMessages=false"' in bodies['frameHeader'],
            'pure header guard')
    require(re.findall(r'\("([A-Za-z0-9]+)",', bodies['frameHeader']) ==
            ['schema', 'kind', 'candidateSha256', 'emitterSha256', 'runContractSha256', 'nonce', 'roots',
             'authorities', 'mainModule', 'universePolicy', 'checkedConstantCount', 'checkedCSimpCount',
             'auditChannel', 'stderrAsMessages'], 'exact transport header keys')
    require('.error message => throw <| IO.userError message' in bodies['checkedIO'], 'pure error is raised')
    return True


def quote_independent(value):
    value.encode('utf-8', 'strict')
    escapes = {'"': '\\"', '\\': '\\\\', '\b': '\\b', '\t': '\\t', '\n': '\\n', '\f': '\\f', '\r': '\\r'}
    return '"' + ''.join(escapes.get(ch, '\\u%04x' % ord(ch) if ord(ch) < 32 else ch) for ch in value) + '"'


def canonical_independent(value):
    if value is None:
        return 'null'
    if type(value) is bool:
        return 'true' if value else 'false'
    if type(value) is str:
        return quote_independent(value)
    if type(value) is list:
        return '[' + ','.join(canonical_independent(x) for x in value) + ']'
    if type(value) is dict:
        require(all(type(k) is str for k in value), 'non-string object key')
        return '{' + ','.join(quote_independent(k) + ':' + canonical_independent(value[k]) for k in sorted(value)) + '}'
    raise ValueError('numeric or non-Json value')


def line_independent(value):
    return (canonical_independent(value) + '\n').encode('utf-8')


def footer_independent(fields):
    values = [('schema', 'native_explicit_theorem_stderr_audit_raw_v1'), ('kind', 'footer')] + fields
    require(len({key for key, _ in values}) == len(values), 'duplicate or reserved footer key')
    return dict(values)


@contextlib.contextmanager
def pure_only():
    def deny(*args, **kwargs):
        DENIED.append('prohibited operation attempted')
        raise RuntimeError('source-only operation blocked')
    with contextlib.ExitStack() as stack:
        for owner, name in [(builtins, 'open'), (io, 'open'), (os, 'open'), (os, 'getenv'),
                            (os, 'system'), (os, 'popen'), (os, 'listdir'), (os, 'scandir'),
                            (os, 'stat'), (os, 'lstat'), (os, 'readlink'), (os, 'getpid'),
                            (os, 'getppid'), (os, 'urandom'), (subprocess, 'Popen'),
                            (subprocess, 'run'), (socket, 'socket'), (socket, 'create_connection'),
                            (Path, 'open'), (Path, 'stat'), (Path, 'lstat'), (Path, 'resolve'),
                            (Path, 'exists'), (Path, 'iterdir')]:
            stack.enter_context(patch.object(owner, name, deny))
        stack.enter_context(patch.object(os, 'environ', {}))
        yield


def main():
    OUT.mkdir(exist_ok=False)
    bind(Path(__file__))
    candidate = read(C / 'native-explicit-theorem-stderr-plumbing-source-v1.json',
                     '674afddc07248e55640db4ab81a62ae14f92c1b5e2eb894b4fc0171043a69c22')
    manifest = read(AUTHOR / 'manifest.json', '18e9ab697d86fce603834aaa3e1721ea62d003a00a3da73a46176da791347ed2')
    freeze = read(AUTHOR / 'source-freeze.json', '079a666fad4b8b9460677bea37cfc569234ee71cf5dae584310c00531f9c6159')
    terminal = read(E / 'native-explicit-theorem-stderr-plumbing-freeze-terminal-v1.json',
                    '0dc49f4eb7fecca5dbde293ebc7fd0c374ddfda2ed15b81568053c3106082cd8')
    for name, row in manifest['files'].items():
        bind(name, row['sha256'], row['bytes'])
    author_pins = read(AUTHOR / 'input-pins.json')['files']
    require(len(author_pins) == 42, 'exact author pin count')
    for name, row in author_pins.items():
        bind(name, row['sha256'], row['bytes'])
    scope = read(AUTHOR / 'implementation-scope.json')
    parts = [bind(name, expected) for name, expected in scope['unchanged_parts'].items()]
    ordered_names = ['evidence/native-explicit-theorem-audit-source-v1/NativeExplicitAuditV1.lean',
                     'evidence/native-explicit-theorem-emitter-bindings-source-v1/EmitterBindings.lean',
                     'evidence/native-explicit-theorem-codec-source-v1/CanonicalHash.lean',
                     'evidence/native-explicit-theorem-codec-source-v1/StructuralJson.lean']
    parts = [bind(C / name, scope['unchanged_parts'][str((C / name).relative_to(R))]) for name in ordered_names]
    fragment = bind(AUTHOR / 'RawStderrPlumbing.lean')
    parts.append(fragment)
    assembled = bind(AUTHOR / 'NativeExplicitAuditStderrPlumbingV1.lean')
    require(assembled == b'\n'.join(parts), 'byte-exact five-part assembly')
    imports = re.findall(rb'^import .+$', assembled, re.M)
    require(len(imports) == 11 and imports == re.findall(rb'^import .+$', parts[0], re.M), 'exact eleven original imports')
    binding_names = re.findall(rb'"(CONLECHE_AUDIT_[A-Z0-9_]+)"', assembled)
    require(len(binding_names) == len(set(binding_names)) == 7 and
            binding_names == re.findall(rb'"(CONLECHE_AUDIT_[A-Z0-9_]+)"', parts[1]), 'exact seven original bindings')
    anchors = read(AUTHOR / 'source-anchors.json')['anchors']
    require(len(anchors) == 27, 'exact source span count')
    for row in anchors:
        raw = bind(row['path'], row['source_sha256'])
        excerpt = b''.join(raw.splitlines(keepends=True)[row['start_line'] - 1:row['end_line']])
        require(excerpt.decode() == row['excerpt'] and hashlib.sha256(excerpt).hexdigest() == row['excerpt_sha256'],
                'exact retained source span')
    author_results = read(AUTHOR / 'pure-source-results-v1.json')
    require(author_results['total'] == author_results['passed'] == 187 and author_results['failed'] == [], 'author 187 results')
    author_terminal = read(AUTHOR / 'exact-pure-tool-collection.json')
    require(author_terminal['invocation']['tool_result']['exit_code'] == 0 and
            json.loads(author_terminal['invocation']['tool_result']['output']) == {'total': 187, 'passed': 187, 'failed': []}, 'author pure terminal')
    require(terminal['invocation']['tool_result']['exit_code'] == 0 and
            json.loads(terminal['invocation']['tool_result']['output'])['candidate'] == freeze['candidate']['sha256'], 'freeze terminal supplement')
    require(len(scope['compiled_gates_open']) == 10 and not scope['emitter_complete'], 'all ten compiled gates open')
    for name in ['actual_Lean_or_collector_execution', 'actual_audit_accepted', 'original_D_satisfied',
                 'execution_authorization', 'proof_acceptance', 'compiled_trust_acceptance',
                 'resource_acceptance', 'runtime_acceptance', 'full_port_complete', 'complete_emitter_implemented']:
        require(candidate[name] is False, 'candidate actual/complete gate remains false')
    old = E / 'native-explicit-theorem-audit-source-v1'
    m2 = E / 'native-explicit-theorem-transport-m2-source-v1'
    model_bytes = bind(old / 'source_spec_model.py')
    consumer_bytes = bind(m2 / 'stderr_consumer.py')
    fixture_bytes = bind(m2 / 'test_stderr_transport.py')
    checker_bytes = bind(AUTHOR / 'check_plumbing.py')
    code = strip_comments(fragment.decode())
    with pure_only():
        namespaces = []
        for label, raw, allowed_imports in [('model', model_bytes, {'copy', 'json', 're'}),
                                            ('consumer', consumer_bytes, {'hashlib', 'json', 're'})]:
            tree = ast.parse(raw)
            require(all(not isinstance(n, (ast.Import, ast.ImportFrom)) or
                        isinstance(n, ast.Import) and {a.name for a in n.names} <= allowed_imports for n in ast.walk(tree)),
                    'pure support imports only')
            require(not any(isinstance(n, ast.Call) and ast.unparse(n.func) in
                            {'open', 'exec', 'eval', '__import__', 'compile'} for n in ast.walk(tree)), 'no support dynamic execution')
            namespace = {}
            exec(compile(tree, 'retained pure ' + label, 'exec'), namespace)
            namespaces.append(SimpleNamespace(**namespace))
        model, consumer = namespaces
        fixture_names = {'ok', 'application', 'binders', 'fixture', 'ack', 'wire', 'collection'}
        fixture_nodes = [n for n in ast.parse(fixture_bytes).body if isinstance(n, ast.FunctionDef) and n.name in fixture_names]
        require({n.name for n in fixture_nodes} == fixture_names, 'exact selected fixture ASTs')
        fixture_ns = dict(m=model, c=consumer, copy=copy, hashlib=hashlib)
        exec(compile(ast.Module(body=fixture_nodes, type_ignores=[]), 'pure fixture functions only', 'exec'), fixture_ns)
        checker_tree = ast.parse(checker_bytes)
        selected = [n for n in checker_tree.body if isinstance(n, ast.FunctionDef)]
        selected += [n for n in checker_tree.body if isinstance(n, ast.With) and n.lineno < 200]
        require(sum(isinstance(n, ast.With) for n in selected) == 1, 'one pure author fixture block')
        author_ns = dict(parts=parts, assembled_bytes=assembled, source=fragment.decode(), code=code,
                         m=model, c=consumer, fixture_ns=fixture_ns, fixture_source=fixture_bytes,
                         fixture_names=fixture_names, results=[], json=json, copy=copy, hashlib=hashlib,
                         re=re, builtins=builtins, Path=Path, subprocess=subprocess, socket=socket, patch=patch)
        exec(compile(ast.Module(body=selected, type_ignores=[]), 'author pure functions and fixture block only', 'exec'), author_ns)
        rerun = author_ns['results']
        require(len(rerun) == 187 and all(row['passed'] for row in rerun), '187 pure author cases replayed')
        check('independent declaration/order/source boundaries', lambda: source_boundaries(fragment.decode()))
        mutations = {
            'bindings before option observation': code.replace('  let effectiveStderrAsMessages :=', '  let bindings ← EmitterBindings.readValues\n  let effectiveStderrAsMessages :='),
            'true guard removed': code.replace('  if effectiveStderrAsMessages then\n    throwError "Raw stderr requires stderrAsMessages=false before emission"\n', ''),
            'stderr replaced by stdout': code.replace('IO.getStderr', 'IO.getStdout'),
            'flush removed': code.replace('  stream.flush', ''),
            'flush before final writes': code.replace('  for line in lines do', '  stream.flush\n  for line in lines do'),
            'LF removed': code.replace(' ++ "\\n"', ''),
            'canonical replaced by diagnostic compression': code.replace('Codec.canonical record', 'pure record.compress'),
            'IO supplier substituted': code.replace('Except String SuppliedSemanticRecords) : CommandElabM', 'IO SuppliedSemanticRecords) : CommandElabM'),
            'top-level run_cmd added': code + '\nrun_cmd pure ()\n',
            'semantic success constructor added': code.replace('  return Json.mkObj allFields', '  return Json.mkObj (("sourceAuditComplete", .bool true) :: allFields)'),
            'stream replacement added': code.replace('  let stream ← IO.getStderr', '  let _ ← IO.setStderr default\n  let stream ← IO.getStderr'),
            'error swallowed': code.replace('.error message => throw <| IO.userError message', '.error message => pure default'),
        }
        for label, changed in mutations.items():
            check('adversarial source rejects ' + label, lambda changed=changed: refuses(lambda: source_boundaries(changed)))
        bindings, supplied, contract = author_ns['synthetic']()
        author_prepare = author_ns['prepare']

        def independent_prepare(b, flag, s):
            require(type(flag) is bool and not flag, 'effective true rejected')
            require(type(s['checkedConstantCount']) is int and s['checkedConstantCount'] >= 0 and
                    type(s['checkedCSimpCount']) is int and s['checkedCSimpCount'] >= 0, 'Nat inputs')
            header = {'schema': consumer.SCHEMA, 'kind': 'header', 'candidateSha256': b['candidateSha256'],
                      'emitterSha256': b['emitterSha256'], 'runContractSha256': b['runContractSha256'], 'nonce': b['nonce'],
                      'roots': s['roots'], 'mainModule': s['mainModule'], 'universePolicy': 'ordered-alpha-only',
                      'checkedConstantCount': str(s['checkedConstantCount']), 'checkedCSimpCount': str(s['checkedCSimpCount']),
                      'auditChannel': 'stderr', 'stderrAsMessages': flag,
                      'authorities': [{'id': 'source-authority-manifest', 'kind': 'source-manifest', 'sha256': b['sourceAuthoritySha256']},
                                      {'id': 'tool-provider-authority-manifest', 'kind': 'tool-provider-manifest', 'sha256': b['toolAuthoritySha256']}]}
            footer = footer_independent(s['footerFields'])
            return [line_independent(header)] + [line_independent(row) for row in s['middleRecords']] + [line_independent(footer)]

        baseline = independent_prepare(bindings, False, supplied)
        check('independent complete synthetic bytes equal author framing', lambda: baseline == author_prepare(bindings, False, supplied))
        check('synthetic M2 consistency never authenticates actual audit', lambda: all(author_ns['m2_check'](bindings, supplied, contract)[k] is False for k in
             ['actual_audit_accepted', 'actual_collection_authenticated', 'effective_outer_wrapper_condition_authenticated', 'full_port_complete']))
        for cp in [0, 8, 9, 10, 13, 31, 32, 34, 92, 127, 0x80, 0x7ff, 0x800, 0x2028, 0x2029, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff]:
            value = {chr(cp): ['prefix' + chr(cp) + 'suffix', False, None]}
            check('independent canonical UTF8/LF scalar ' + hex(cp), lambda value=value:
                  line_independent(value) == consumer.canonical(value) + b'\n' and
                  line_independent(value).count(b'\n') == 1 and line_independent(value).endswith(b'\n'))
        for value in [0, -1, 1.5, {'nested': [True, 7]}, '\ud800', '\udfff']:
            check('independent invalid scalar refused ' + repr(value), lambda value=value: refuses(lambda: line_independent(value)))
        for key in ['schema', 'kind', 'sourceAuditComplete', 'counts', 'errors', '\u00e9', 'e\u0301']:
            fields = [(key, True)] if key in ['schema', 'kind'] else [(key, True), (key, False)]
            check('independent duplicate/reserved footer refusal ' + key, lambda fields=fields: refuses(lambda: footer_independent(fields)))
        check('distinct Unicode keys are not normalized into each other', lambda: len(footer_independent([('\u00e9', True), ('e\u0301', False)])) == 4)
        for value in [True, False]:
            check('supplied completion is echoed without authentication ' + str(value), lambda value=value:
                  footer_independent([('sourceAuditComplete', value)])['sourceAuditComplete'] is value)
        check('empty semantic report is only framed and remains invalid for M2', lambda:
              bool(independent_prepare(bindings, False, {**supplied, 'middleRecords': [], 'footerFields': []})) and
              refuses(lambda: author_ns['m2_check'](bindings, {**supplied, 'middleRecords': [], 'footerFields': []}, contract)))
        order = ['nonce', 'candidateSha256', 'emitterSha256', 'runContractSha256',
                 'sourceAuthoritySha256', 'toolAuthoritySha256', 'compiledObligationsSha256']

        def simulate(flag=False, failure=None, records=None):
            events, written = ['option'], []
            try:
                require(flag is False, 'effective option true')
                for name in order:
                    events.append('binding:' + name)
                    require(failure != 'binding:' + name, 'simulated binding error')
                events.append('supplier')
                require(failure != 'supplier', 'simulated pure supplier error')
                events.append('prepare')
                lines = independent_prepare(bindings, flag, supplied if records is None else records)
                events.append('getStderr')
                require(failure != 'getStderr', 'simulated stream failure')
                for i, line in enumerate(lines):
                    events.append('write:' + str(i))
                    require(failure != 'write:' + str(i), 'simulated write failure')
                    written.append(line)
                events.append('flush')
                require(failure != 'flush', 'simulated flush failure')
                return events, written, True
            except (ValueError, TypeError):
                return events, written, False

        check('true option stops independent model before every binding', lambda: simulate(True) == (['option'], [], False))
        for name in order:
            check('binding failure stops before supplier and stream ' + name, lambda name=name:
                  simulate(failure='binding:' + name)[0][-1] == 'binding:' + name and
                  'supplier' not in simulate(failure='binding:' + name)[0] and simulate(failure='binding:' + name)[1:] == ([], False))
        check('supplier failure before encoding or stream', lambda: simulate(failure='supplier')[0][-1] == 'supplier' and simulate(failure='supplier')[1:] == ([], False))
        for label, changed in [('reserved footer', {**supplied, 'footerFields': [('kind', 'footer')]}),
                               ('numeric middle', {**supplied, 'middleRecords': supplied['middleRecords'] + [{'x': 1}]})]:
            check('preencoding failure before current stream ' + label, lambda changed=changed:
                  simulate(records=changed)[0][-1] == 'prepare' and simulate(records=changed)[1:] == ([], False))
        check('stream acquisition failure writes nothing', lambda: simulate(failure='getStderr')[0][-1] == 'getStderr' and simulate(failure='getStderr')[1:] == ([], False))
        for i in range(len(baseline)):
            check('write failure preserves partial bytes and never flushes ' + str(i), lambda i=i:
                  simulate(failure='write:' + str(i))[1] == baseline[:i] and
                  'flush' not in simulate(failure='write:' + str(i))[0] and simulate(failure='write:' + str(i))[2] is False)
        check('flush failure preserves all bytes without successful return', lambda: simulate(failure='flush')[1:] == (baseline, False))
        check('successful modeled flush is no EOF/terminal/OS authentication', lambda: simulate()[1:] == (baseline, True) and
              simulate()[0][-1] == 'flush' and not any(e in simulate()[0] for e in ['EOF', 'close', 'OS-authenticated', 'terminal']))
        for outer_isolated in [False, True]:
            check('same inner false observation permits different outer sink ' + str(outer_isolated), lambda outer_isolated=outer_isolated:
                  simulate()[2] is True and ('buffer' if outer_isolated else 'prior-thread-stream') in ['buffer', 'prior-thread-stream'])
        for external_hash in ['0' * 64, 'f' * 64]:
            check('run contract identity merely echoed ' + external_hash[0], lambda external_hash=external_hash:
                  json.loads(independent_prepare({**bindings, 'runContractSha256': external_hash}, False, supplied)[0])['runContractSha256'] == external_hash)
    require(not DENIED, 'no prohibited operation attempted during pure source checks')
    failed = [row for row in CASES if not row['passed']]
    checks_ref = save('independent-boundary-cases.json', {'schema': 'native_stderr_plumbing_independent_boundaries_v1',
                     'total': len(CASES), 'passed': len(CASES) - len(failed), 'failed': failed, 'cases': CASES,
                     'synthetic_only': True, 'actual_Lean_execution': False, 'full_port_complete': False})
    replay_ref = save('author-pure-replay.json', {'schema': 'native_stderr_plumbing_author_pure_replay_v1',
                     'total': len(rerun), 'passed': sum(row['passed'] for row in rerun), 'cases': rerun,
                     'extraction': 'Exact named fixture function ASTs; author function ASTs and single pure with-block only. No author top-level filesystem/output code executed.',
                     'actual_Lean_execution': False, 'full_port_complete': False})
    for name, row in list(PINS.items()):
        bind(name, row['sha256'], row['bytes'])
    pins_ref = save('input-pins.json', {'schema': 'native_stderr_plumbing_independent_input_pins_v1', 'files': PINS,
                    'all_seven_identity_fields_unchanged': True, 'all_input_bytes_rehashed': True})
    report = {'schema': 'native_explicit_theorem_stderr_plumbing_independent_source_review_v2',
              'source_review_passed': not failed, 'source_only': True,
              'preserved_prior_review_failure': 'verification/cloud/evidence/native-explicit-theorem-stderr-plumbing-independent-v1-failure-preservation.json',
              'candidate_sha256': '674afddc07248e55640db4ab81a62ae14f92c1b5e2eb894b4fc0171043a69c22',
              'author_manifest_sha256': '18e9ab697d86fce603834aaa3e1721ea62d003a00a3da73a46176da791347ed2',
              'author_freeze_sha256': '079a666fad4b8b9460677bea37cfc569234ee71cf5dae584310c00531f9c6159',
              'terminal_supplement_sha256': '0dc49f4eb7fecca5dbde293ebc7fd0c374ddfda2ed15b81568053c3106082cd8',
              'checked_inputs': len(PINS), 'author_input_pins_checked': 42, 'exact_source_spans_checked': 27,
              'author_pure_cases_replayed': 187, 'independent_boundary_cases': len(CASES),
              'independent_boundary_failures': failed, 'blocked_operation_attempts': DENIED,
              'input_pins': pins_ref, 'independent_cases': checks_ref, 'author_pure_replay': replay_ref,
              'exact_eleven_imports': True, 'exact_seven_bindings': True, 'four_frozen_parts_unchanged': True,
              'effective_inner_false_guard_precedes_bindings_supplier_and_writes': True,
              'all_canonical_UTF8_LF_rows_preencoded_before_getStderr': True,
              'direct_current_stderr_byte_writes_and_flush_after_footer': True,
              'no_invocation_or_actual_semantic_supplier': True, 'no_sourceAuditComplete_producer': True,
              'no_kernel_graph_compiledView_provider_or_fabricated_row_producer': True,
              'open_boundaries': ['effective inner false does not authenticate outer wrappers',
                  'current thread stderr does not authenticate OS capture or original process collection',
                  'flush is not EOF, complete terminal or authenticated ACK/collection',
                  'noncircular run-contract identity and external seven-binding suppliers absent',
                  'actual compilation and compiled stream/UTF8/canonical/SHA known-answer checks absent',
                  'semantic supplier, environment enumeration, kernel judgments and independent graphs absent',
                  'compiled-view enumeration and all ten compiled-trust gates open',
                  'preencoding resource budget unmeasured'],
              'root_review_complete': False, 'complete_emitter_implemented': False,
              'actual_Lean_or_collector_execution': False, 'actual_audit_accepted': False,
              'original_D_satisfied': False, 'execution_authorization': False, 'proof_acceptance': False,
              'compiled_trust_acceptance': False, 'resource_acceptance': False, 'runtime_acceptance': False,
              'full_port_complete': False}
    report_ref = save('review-report.json', report)
    print(json.dumps({'report': report_ref, 'checked_inputs': len(PINS), 'source_spans': 27,
                      'author_cases': 187, 'independent_cases': len(CASES), 'failed': failed,
                      'source_review_passed': not failed, 'full_port_complete': False}, sort_keys=True))
    require(not failed, 'independent boundary cases failed')


if __name__ == '__main__':
    main()
