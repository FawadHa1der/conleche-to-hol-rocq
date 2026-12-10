"""Pure M2 stderr consistency checker; no IO, Lean execution or acceptance.

The caller supplies the exact pinned structural model and independently bound
run contract, exact ACK bytes and exact collection bytes. Successful validation is NOT authentication of that
caller, a kernel judgment, compiled trust, or a complete audit implementation.
"""
import hashlib
import json
import re

SCHEMA = 'native_explicit_theorem_stderr_audit_raw_v1'
GATES = ['environment_enumeration_provider', 'private_ir_companions',
         'initializer_source_ir_native_order', 'source_compiler_evaluation',
         'compiled_provider_resolution', 'replacement_correspondence',
         'csimp_history_phase_callsites', 'ptr_eq_representation',
         'kernel_ffi_authentication', 'protected_tree_no_artifacts']
HEX = re.compile(r'[0-9a-f]{64}\Z', re.ASCII)
NAT = re.compile(r'(?:0|[1-9][0-9]*)\Z', re.ASCII)


def fail(message):
    raise ValueError(message)


def obj(value, keys):
    if type(value) is not dict or set(value) != set(keys.split()):
        fail('closed object keys: ' + keys)


def scalar(value):
    if type(value) is str:
        value.encode('utf-8', errors='strict')
    elif value is None or type(value) is bool:
        pass
    elif type(value) is list:
        for v in value:
            scalar(v)
    elif type(value) is dict:
        for k, v in value.items():
            if type(k) is not str:
                fail('non-string object key')
            scalar(k)
            scalar(v)
    else:
        fail('JSON numeric values forbidden; integers are decimal strings')


def string(value):
    if type(value) is not str:
        fail('string required')
    scalar(value)


def nat(value):
    if type(value) is not str or NAT.fullmatch(value) is None:
        fail('canonical ASCII Nat required')


def sha(value):
    if type(value) is not str or HEX.fullmatch(value) is None:
        fail('SHA256 required')


def boolean(value):
    if type(value) is not bool:
        fail('Boolean required')


def array(value):
    if type(value) is not list:
        fail('array required')


def canonical(value):
    scalar(value)
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(',', ':'), allow_nan=False).encode('utf-8')


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def parse_json(raw):
    if type(raw) is not bytes:
        fail('raw bytes required')
    def pairs(rows):
        result = {}
        for k, v in rows:
            if k in result:
                fail('duplicate JSON key')
            result[k] = v
        return result
    def number(_):
        fail('all JSON numeric tokens forbidden, including overflow/nonfinite')
    value = json.loads(raw.decode('utf-8', errors='strict'), object_pairs_hook=pairs,
                       parse_int=number, parse_float=number, parse_constant=number)
    scalar(value)
    if canonical(value) != raw:
        fail('noncanonical JSON bytes')
    return value


def origin(m, value):
    if type(value) is not dict or value.get('tag') not in ('local', 'imported'):
        fail('origin tag')
    obj(value, 'tag module' if value['tag'] == 'local' else 'tag module index')
    m.validate('Name', value['module'])
    if value['tag'] == 'imported':
        nat(value['index'])


def expected_roots(m):
    return [m.name('ConLeche', 'model_exists'), m.name('ConLeche', 'no_False_declaration'),
            m.name('ConLeche', 'NativeExplicitAuditV1', 'model_exists_checked'),
            m.name('ConLeche', 'NativeExplicitAuditV1', 'no_False_declaration_checked')]


def names(m, value, unique=False):
    m.validate(['Name'], value)
    if unique and len({m.key(n) for n in value}) != len(value):
        fail('duplicate Name')


def contract_check(m, contract):
    scalar(contract)
    obj(contract, 'schema candidateSha256 emitterSha256 runContractSha256 nonce roots '
                  'authorities mainModule universePolicy expectedConstantNames expectedCSimpEntries providers '
                  'compiledObligationsSha256 expectedStdoutSha256 expectedStdoutBytes auditChannel requiredStderrAsMessages')
    if contract['schema'] != 'native_explicit_theorem_stderr_run_contract_v1':
        fail('run contract schema')
    for field in ('candidateSha256', 'emitterSha256', 'runContractSha256',
                  'compiledObligationsSha256', 'expectedStdoutSha256'):
        sha(contract[field])
    nat(contract['expectedStdoutBytes'])
    boolean(contract['requiredStderrAsMessages'])
    if (contract['auditChannel'] != 'stderr' or contract['requiredStderrAsMessages'] is not False
            or contract['expectedStdoutSha256'] != hashlib.sha256(b'').hexdigest()
            or contract['expectedStdoutBytes'] != '0'):
        fail('stderr route requires a false effective option and empty stdout')
    sha(contract['nonce'])
    if contract['roots'] != expected_roots(m):
        fail('exact four roots')
    if contract['mainModule'] != m.name('NativeExplicitAuditV1'):
        fail('main module')
    if contract['universePolicy'] != 'ordered-alpha-only':
        fail('universe policy')
    array(contract['authorities'])
    ids = []
    for a in contract['authorities']:
        obj(a, 'id kind sha256')
        string(a['id']); string(a['kind']); sha(a['sha256'])
        if not a['id'] or not a['kind']:
            fail('empty authority')
        ids.append(a['id'])
    if not ids or len(ids) != len(set(ids)):
        fail('authority set')
    names(m, contract['expectedConstantNames'], True)
    keys = [m.key(n) for n in contract['expectedConstantNames']]
    if keys != sorted(keys):
        fail('environment names not canonical order')
    if not set(map(m.key, contract['roots'])) <= set(keys):
        fail('root missing from independent environment contract')
    m.validate(['CSimpEntry'], contract['expectedCSimpEntries'])
    csimp_keys = [m.key(e['fromDeclName']) for e in contract['expectedCSimpEntries']]
    if csimp_keys != sorted(set(csimp_keys)):
        fail('complete final csimp map order/duplicate source')
    if any(m.key(n) not in keys for e in contract['expectedCSimpEntries'] for n in e.values()):
        fail('contract csimp reference outside environment')
    array(contract['providers'])
    refs = []
    for p in contract['providers']:
        obj(p, 'ref origin identitySha256 sourceSha256 privateCompanionsSha256')
        string(p['ref']); origin(m, p['origin'])
        for k in ('identitySha256', 'sourceSha256', 'privateCompanionsSha256'):
            sha(p[k])
        if not p['ref']:
            fail('empty provider ref')
        refs.append(p['ref'])
    if not refs or len(refs) != len(set(refs)):
        fail('provider refs')
    return {p['ref']: p for p in contract['providers']}


def safety(info):
    tag, val = info
    if tag == 'defnInfo':
        return val['safety']
    return 'unsafe' if val.get('isUnsafe', False) else 'safe'


def alpha_part(m, expr, params):
    """Binder-name-only normalization inside an already checked binder context."""
    def level(x):
        if x[0] == 'param':
            return ['universeBinder', str([m.key(n) for n in params].index(m.key(x[1])))]
        if x[0] == 'succ':
            return ['succ', level(x[1])]
        if x[0] in ('max', 'imax'):
            return [x[0], level(x[1]), level(x[2])]
        return x
    def walk(x):
        tag = x[0]
        if tag == 'sort': return [tag, level(x[1])]
        if tag == 'const': return [tag, x[1], [level(v) for v in x[2]]]
        if tag == 'app': return [tag, walk(x[1]), walk(x[2])]
        if tag in ('lam', 'forallE'):
            return [tag, ['anonymous'], walk(x[2]), walk(x[3]), x[4]]
        if tag == 'letE':
            return [tag, ['anonymous'], walk(x[2]), walk(x[3]), walk(x[4]), x[5]]
        if tag == 'mdata': return [tag, x[1], walk(x[2])]
        if tag == 'proj': return [tag, x[1], x[2], walk(x[3])]
        return x
    return walk(expr)


def alias_check(m, val, original, arity):
    if val['levelParams'] != [m.name('w')]:
        fail('exact ordered universe list, including unused binders')
    m.closed_expr(val['type'], val['levelParams'])
    m.closed_expr(val['value'], val['levelParams'])
    proof, declared = val['value'], val['type']
    for _ in range(arity):
        if proof[0] != 'lam' or declared[0] != 'forallE':
            fail('alias/type binder count')
        if proof[4] != declared[4]:
            fail('lambda/type BinderInfo disagreement')
        if alpha_part(m, proof[2], val['levelParams']) != alpha_part(m, declared[2], val['levelParams']):
            fail('lambda/type domain disagreement')
        proof, declared = proof[3], declared[3]
    if declared[0] == 'forallE':
        fail('extra declared alias binder')
    m.verify_alias_application(val['value'], original, m.name('w'), arity)


def expr_global_checks(m, expr, params, by_name):
    m.closed_expr(expr, params)
    def walk(x):
        if x[0] == 'const':
            k = m.key(x[1])
            if k not in by_name or len(x[2]) != len(by_name[k][1]['levelParams']):
                fail('constant reference or universe application arity')
        if x[0] == 'proj' and m.key(x[1]) not in by_name:
            fail('projection type missing')
        for c in m.children(x): walk(c)
    walk(expr)


def judgment(m, value, kind, require_true=False):
    if type(value) is not dict or value.get('tag') not in ('ok', 'error'):
        fail('judgment tag')
    if value['tag'] == 'error':
        obj(value, 'tag error'); string(value['error'])
        fail('reported judgment error')
    obj(value, 'tag value')
    m.validate(kind, value['value'])
    if require_true and value['value'] is not True:
        fail('false required judgment')
    return value['value']


def option_name(m, value):
    if value == ['none']:
        return None
    if type(value) is list and len(value) == 2 and value[0] == 'some':
        m.validate('Name', value[1]); return value[1]
    fail('Option Name encoding')


def parse_record(raw, label):
    if type(raw) is not bytes or not raw or not raw.endswith(b'\n'):
        fail(label + ' must be complete canonical JSON plus LF')
    return parse_json(raw[:-1])


def collection_check(stdout, stderr, ack_raw, collection_raw, ack, contract):
    """Check reported collection consistency, never authenticate its supplier."""
    record = parse_record(collection_raw, 'collection')
    obj(record, 'schema nonce runContractSha256 ackSha256 ackBytes streams terminal complete errors')
    if record['schema'] != 'native_explicit_theorem_stderr_collection_v1':
        fail('collection schema')
    for key in ('nonce', 'runContractSha256', 'ackSha256'): sha(record[key])
    nat(record['ackBytes']); boolean(record['complete']); array(record['errors'])
    if (record['nonce'] != contract['nonce'] or record['runContractSha256'] != contract['runContractSha256']
            or record['ackSha256'] != hashlib.sha256(ack_raw).hexdigest()
            or record['ackBytes'] != str(len(ack_raw)) or record['complete'] is not True
            or record['errors'] != []):
        fail('exact collection/ACK identity or completeness differs')
    obj(record['streams'], 'stdout stderr')
    for name, raw in (('stdout', stdout), ('stderr', stderr)):
        observed = record['streams'][name]
        obj(observed, 'sha256 bytes eof complete truncated')
        sha(observed['sha256']); nat(observed['bytes'])
        for key in ('eof', 'complete', 'truncated'): boolean(observed[key])
        if (observed['sha256'] != hashlib.sha256(raw).hexdigest()
                or observed['bytes'] != str(len(raw)) or observed['eof'] is not True
                or observed['complete'] is not True or observed['truncated'] is not False):
            fail('complete actual ' + name + ' bytes and EOF required')
    terminal = record['terminal']
    obj(terminal, 'producerExit exited collected timedOut resourceStopped cancelled')
    nat(terminal['producerExit'])
    for key in ('exited', 'collected', 'timedOut', 'resourceStopped', 'cancelled'): boolean(terminal[key])
    if (terminal['producerExit'] != '0' or terminal['producerExit'] != ack['producerExit']
            or terminal['exited'] is not True or terminal['collected'] is not True
            or terminal['timedOut'] is not False or terminal['resourceStopped'] is not False
            or terminal['cancelled'] is not False):
        fail('collected successful terminal required; flush/footer is insufficient')


def validate_stream(stdout, stderr, ack_raw, collection_raw, contract, m):
    """Pure consistency of supplied bytes and reports; all actual gates stay open."""
    providers = contract_check(m, contract)
    if type(stdout) is not bytes or type(stderr) is not bytes:
        fail('actual complete stdout and stderr bytes required')
    if stdout != b'':
        fail('actual stdout must be empty, with no filtering or stream swapping')
    if not stderr or not stderr.endswith(b'\n'):
        fail('complete LF-terminated stderr byte stream required')
    raw = stderr
    lines = raw[:-1].split(b'\n')
    rows = [parse_json(line) for line in lines]
    ack = parse_record(ack_raw, 'ACK')
    obj(ack, 'schema nonce runContractSha256 auditChannel stdoutSha256 stdoutBytes records '
             'stderrSha256 stderrBytes producerExit collected complete')
    if ack['schema'] != 'native_explicit_theorem_stderr_collector_ack_v1': fail('ACK schema')
    for field in ('nonce', 'runContractSha256', 'stdoutSha256', 'stderrSha256'): sha(ack[field])
    for field in ('stdoutBytes', 'records', 'stderrBytes', 'producerExit'): nat(ack[field])
    for field in ('collected', 'complete'): boolean(ack[field])
    if (ack['nonce'] != contract['nonce'] or ack['runContractSha256'] != contract['runContractSha256']
            or ack['auditChannel'] != 'stderr'
            or ack['stdoutSha256'] != hashlib.sha256(stdout).hexdigest()
            or ack['stdoutBytes'] != str(len(stdout)) or ack['records'] != str(len(rows))
            or ack['stdoutSha256'] != contract['expectedStdoutSha256']
            or ack['stdoutBytes'] != contract['expectedStdoutBytes']
            or ack['stderrSha256'] != hashlib.sha256(stderr).hexdigest()
            or ack['stderrBytes'] != str(len(stderr))
            or ack['producerExit'] != '0' or ack['collected'] is not True or ack['complete'] is not True):
        fail('independently bound stderr ACK mismatch or unsuccessful process')
    collection_check(stdout, stderr, ack_raw, collection_raw, ack, contract)
    count = len(contract['expectedConstantNames'])
    if len(rows) != 2 * count + 7:
        fail('exact complete record count')
    header, footer = rows[0], rows[-1]
    obj(header, 'schema kind candidateSha256 emitterSha256 runContractSha256 nonce roots '
                'authorities mainModule universePolicy checkedConstantCount checkedCSimpCount auditChannel stderrAsMessages')
    if header['schema'] != SCHEMA or header['kind'] != 'header': fail('header')
    boolean(header['stderrAsMessages'])
    if header['auditChannel'] != 'stderr' or header['stderrAsMessages'] is not False:
        fail('stderr header channel and false effective-option observation required')
    for field in ('candidateSha256', 'emitterSha256', 'runContractSha256', 'nonce', 'roots',
                  'authorities', 'mainModule', 'universePolicy'):
        if header[field] != contract[field]: fail('header contract mismatch: ' + field)
    nat(header['checkedConstantCount'])
    if header['checkedConstantCount'] != str(count): fail('environment count mismatch')
    nat(header['checkedCSimpCount'])
    if header['checkedCSimpCount'] != str(len(contract['expectedCSimpEntries'])):
        fail('final csimp map count mismatch')
    constants, by_name, const_rows = [], {}, rows[1:1 + count]
    for index, (row, expected) in enumerate(zip(const_rows, contract['expectedConstantNames'])):
        obj(row, 'kind index info origin providerRef')
        if row['kind'] != 'constant': fail('constant phase')
        nat(row['index'])
        if row['index'] != str(index): fail('constant index')
        m.validate('ConstantInfo', row['info']); origin(m, row['origin']); string(row['providerRef'])
        info = row['info']; val = info[1]
        if val['name'] != expected: fail('constant order/name inventory')
        p = providers.get(row['providerRef'])
        if p is None or p['origin'] != row['origin']: fail('provider origin binding')
        if len(set(map(m.key, val['levelParams']))) != len(val['levelParams']): fail('duplicate universes')
        constants.append(info); by_name[m.key(expected)] = info
    all_names = contract['expectedConstantNames']
    m.strict_graph(constants, all_names, expanded=True)
    for info in constants:
        val = info[1]
        expr_global_checks(m, val['type'], val['levelParams'], by_name)
        if 'value' in val: expr_global_checks(m, val['value'], val['levelParams'], by_name)
        for rule in val.get('rules', []): expr_global_checks(m, rule['rhs'], val['levelParams'], by_name)
    root_rows = rows[1 + count:5 + count]
    for index, row in enumerate(root_rows):
        obj(row, 'kind name original declaredTypeSha256 proofSha256 levelParams rawEquality '
                 'alphaEquality proofCheck proofDefEq typeCheck pairDefEq aliasApplication '
                 'stockAxioms uncachedAxioms expandedGraphSha256 errors')
        if row['kind'] != 'root' or row['name'] != contract['roots'][index]: fail('root order')
        original = contract['roots'][index % 2]
        if row['original'] != original: fail('root original')
        info = by_name[m.key(row['name'])]; tag, val = info
        old = by_name[m.key(original)][1]
        if tag != 'thmInfo': fail('root must expose theorem body')
        if val['levelParams'] != [m.name('w')] or row['levelParams'] != val['levelParams']:
            fail('root exact ordered universe list')
        if row['declaredTypeSha256'] != digest(val['type']) or row['proofSha256'] != digest(val['value']):
            fail('root raw expression binding')
        raw_eq = val['type'] == old['type'] and val['levelParams'] == old['levelParams']
        alpha_eq = m.alpha_type(val['type'], val['levelParams']) == m.alpha_type(old['type'], old['levelParams'])
        if judgment(m, row['rawEquality'], 'Bool') != raw_eq: fail('raw equality claim')
        if not alpha_eq or judgment(m, row['alphaEquality'], 'Bool', True) != alpha_eq: fail('alpha identity')
        inferred = judgment(m, row['proofCheck'], 'Expr')
        expr_global_checks(m, inferred, val['levelParams'], by_name)
        inferred_sort = judgment(m, row['typeCheck'], 'Expr')
        if inferred_sort[0] != 'sort': fail('declared type not inferred Sort')
        expr_global_checks(m, inferred_sort, val['levelParams'], by_name)
        judgment(m, row['proofDefEq'], 'Bool', True); judgment(m, row['pairDefEq'], 'Bool', True)
        if index >= 2:
            alias_check(m, val, original, 6 if index == 2 else 5)
            judgment(m, row['aliasApplication'], 'Bool', True)
        elif row['aliasApplication'] is not None: fail('original alias judgment must be null')
        for field in ('stockAxioms', 'uncachedAxioms'): m.check_axioms(row[field])
        stock = m.strict_graph(constants, [row['name']])
        if stock['axioms'] != sorted(map(m.key, row['uncachedAxioms'])): fail('uncached axiom graph')
        if any(safety(by_name[k]) != 'safe' for k in stock['visited']): fail('unsafe/partial logical dependency')
        expanded = m.strict_graph(constants, [row['name']], expanded=True)
        if row['expandedGraphSha256'] != digest(expanded): fail('expanded structural graph binding')
        if row['errors'] != []: fail('root errors')
    views = rows[5 + count:5 + 2 * count]
    observed_csimp = []
    for crow, row in zip(const_rows, views):
        obj(row, 'kind name safety isUnsafe isPartial externPresent externEntries implementedBy computedField '
                 'csimp regularInit builtinInit isIOUnitRegular isIOUnitBuiltin origin')
        if row['kind'] != 'compiledView' or row['name'] != crow['info'][1]['name']:
            fail('compiled view order/coverage')
        s = safety(crow['info'])
        if row['safety'] != s: fail('compiled safety')
        for field in ('isUnsafe', 'isPartial', 'externPresent', 'computedField', 'isIOUnitRegular', 'isIOUnitBuiltin'):
            boolean(row[field])
        if row['isUnsafe'] != (s == 'unsafe') or row['isPartial'] != (s == 'partial'):
            fail('compiled unsafe/partial flags')
        m.validate(['ExternEntry'], row['externEntries'])
        if not row['externPresent'] and row['externEntries']:
            fail('absent extern attribute has entries')
        replacement = option_name(m, row['implementedBy'])
        regular = option_name(m, row['regularInit']); builtin = option_name(m, row['builtinInit'])
        for n in (replacement, regular, builtin):
            if n is not None and n != ['anonymous'] and m.key(n) not in by_name:
                fail('compiled replacement/initializer declaration missing')
        if replacement == ['anonymous']: fail('anonymous implementedBy target')
        if row['isIOUnitRegular'] != (regular == ['anonymous']) or row['isIOUnitBuiltin'] != (builtin == ['anonymous']):
            fail('initializer anonymous/none distinction')
        if row['origin'] != crow['origin']: fail('compiled origin')
        m.validate(['CSimpEntry'], row['csimp'])
        if len(row['csimp']) > 1: fail('final csimp map has at most one entry per source')
        for triple in row['csimp']:
            if triple['fromDeclName'] != row['name']: fail('csimp source')
            if any(m.key(n) not in by_name for n in triple.values()): fail('csimp reference')
        observed_csimp.extend(row['csimp'])
    if observed_csimp != contract['expectedCSimpEntries']:
        fail('complete final csimp map mismatch')
    obligations = rows[-2]
    obj(obligations, 'kind manifestSha256 gates')
    if obligations['kind'] != 'compiledObligations': fail('compiled obligations phase')
    if obligations['manifestSha256'] != contract['compiledObligationsSha256']: fail('obligations manifest binding')
    array(obligations['gates'])
    if len(obligations['gates']) != len(GATES): fail('complete obligations list')
    for expected, row in zip(GATES, obligations['gates']):
        obj(row, 'id status detail')
        if row['id'] != expected or row['status'] != 'open': fail('unresolved gate silently closed')
        string(row['detail'])
        if not row['detail']: fail('empty obligation detail')
    obj(footer, 'schema kind counts rootCompletion errors openGates sourceAuditComplete')
    if footer['schema'] != SCHEMA or footer['kind'] != 'footer': fail('footer')
    obj(footer['counts'], 'header constant root compiledView compiledObligations')
    expected_counts = dict(header='1', constant=str(count), root='4', compiledView=str(count), compiledObligations='1')
    if footer['counts'] != expected_counts: fail('footer counts')
    if footer['rootCompletion'] != [True, True, True, True]: fail('root completion')
    for v in footer['rootCompletion']: boolean(v)
    if footer['errors'] != [] or footer['openGates'] != GATES: fail('footer errors/open gates')
    boolean(footer['sourceAuditComplete'])
    if footer['sourceAuditComplete'] is not True: fail('incomplete source report')
    return {'schema': 'native_explicit_theorem_stderr_stream_consistency_v1',
            'source_report_consistent': True, 'actual_audit_accepted': False,
            'proof_acceptance': False, 'compiled_trust_accepted': False,
            'full_port_complete': False, 'open_gates': list(GATES),
            'audit_payload_channel': 'stderr',
            'stdout_sha256': hashlib.sha256(stdout).hexdigest(),
            'stderr_sha256': hashlib.sha256(stderr).hexdigest(),
            'ack_sha256': hashlib.sha256(ack_raw).hexdigest(),
            'collection_sha256': hashlib.sha256(collection_raw).hexdigest(),
            'actual_collection_authenticated': False,
            'effective_outer_wrapper_condition_authenticated': False,
            'record_count': str(len(rows)), 'constant_count': str(count),
            'authority_limit': 'Contract, original process streams, ACK, collection/EOF/terminal observations, both isolation conditions, environment/provider enumeration and kernel calls require independent runtime authentication; this function checks their serialized consistency only.'}
