"""Independent bounded source/fictional review; no operational entrypoints.

Every summary/inventory/job/recipe in tests is FICTIONAL IN-MEMORY DATA. The
fixed policy and source metadata are read, but no referenced physical payload,
provider, accepted run, process scanner, or compiler is invoked or authenticated.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path

O = Path(__file__).resolve().parent
E = O.parent
C = E.parent
H = E / 'persistent-string-promotion-v13-post-acceptance-source-v1'
CHECKED = {}
CHECKS = []


def check(label, value):
    if not value: raise AssertionError(label)
    CHECKS.append(label)


def need(value, message):
    if not value: raise ValueError(message)


def refuses(label, function):
    try: function()
    except (ValueError, AssertionError, KeyError, TypeError): CHECKS.append(label)
    else: raise AssertionError(label + ': accepted')


def sha(raw): return hashlib.sha256(raw).hexdigest()
def canonical(value): return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
def pretty(value): return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()


def read(path, expected=None):
    path = Path(path)
    check('bounded source-domain ' + path.name, str(path).startswith(str(C) + '/') and path.suffix in ('.py', '.json', '.md', '.txt'))
    raw = path.read_bytes()
    check('bounded source size ' + path.name, len(raw) <= 16 * 2**20)
    digest = sha(raw)
    check('exact source hash ' + path.name, expected is None or digest == expected)
    check('no conflicting source pin ' + path.name, str(path) not in CHECKED or CHECKED[str(path)] == digest)
    CHECKED[str(path)] = digest
    return raw


def module(raw, name):
    ns = {'__name__': '_independent_source_fixture_' + name, '__file__': '<owned-fictional-source-fixture>'}
    exec(compile(raw, ns['__file__'], 'exec', dont_inherit=True, optimize=0), ns)
    return ns


def definitions(raw):
    text = raw.decode() if type(raw) is bytes else raw
    return {n.name: ast.get_source_segment(text, n) for n in ast.parse(text).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}


manifest = json.loads(read(H / 'manifest.json', '557482ea5d621eaefde418093f7d7750cf3cc140dac3fbf9ea34ed80a523c741'))
freeze = json.loads(read(H / 'freeze.json', 'd44caae89df17d32f3a43213a8ecba24544a4c5a94554834bc6a967c52788fbc'))
check('exact manifest/freeze relationship', freeze['manifest'] == {'path': str(H / 'manifest.json'), 'sha256': CHECKED[str(H / 'manifest.json')]})
check('71 finite author inputs', len(manifest['files']) == manifest['file_count'] == freeze['file_count'] == 71)
total = 0
for path, digest in manifest['files'].items():
    raw = read(path, digest)
    check('exact manifest byte census ' + Path(path).name, len(raw) == manifest['file_bytes'][path])
    total += len(raw)
check('exact aggregate source bytes', total == manifest['source_metadata_bytes'] == 5270690)
for record in (manifest, freeze):
    check('author scope honest', record['source_review_passed'] is False and record['execution_authorization'] is False and
          record['proof_acceptance'] is False and record['full_port_complete'] is False and record['actual_acceptance_created'] is False)
contract = json.loads(read(manifest['contract']['path'], 'f1e9da297d7079389853a0c962e5ce62bb4cbb14265e71598d7a7f0fa068eff3'))
builder_raw = read(H / 'build.py', '2399b15ddcddd9afe74caa395455e385e4dab62f2d9d9b6612b39218eb86ebd1')
fragment_raw = read(H / 'metadata_summary.py', '784a426b80e929e9554fbf0cc4827f6732cc8326332ad5e47675132a45fa6b9d')
current_raw = read(manifest['current_base_fragment']['path'], 'e55c532da9da153825248d02c80478427d6ef4925880c66855af93b093652d96')
builder = module(builder_raw, 'builder')
fragment = module(fragment_raw, 'metadata_fragment')
summary_ref = contract['summary_source']; policy_ref = contract['policy']
summary_raw = read(summary_ref['path'], summary_ref['sha256'])
policy_raw = read(policy_ref['path'], policy_ref['sha256'])
policy = json.loads(policy_raw)
for label, raw in (('builder', builder_raw), ('metadata fragment', fragment_raw)):
    tree = ast.parse(raw)
    check(label + ' no operational top-level statements', all(isinstance(n, (ast.Expr, ast.Import, ast.ImportFrom, ast.Assign, ast.FunctionDef)) for n in tree.body))
    check(label + ' no filesystem or provider call sites', not any(isinstance(n, ast.Call) and
        ((isinstance(n.func, ast.Name) and n.func.id in ('open', 'create_owner', 'make_provider')) or
         (isinstance(n.func, ast.Attribute) and n.func.attr in ('read_bytes', 'write_bytes', 'read_text', 'write_text', 'begin_phase', 'finish_phase', 'summary', 'accounting', 'stat', 'lstat')))
        for n in ast.walk(tree)))

# Independently project the exact fixed-policy summary shape. These records are
# fictional private fixtures, never saved as provider evidence or acceptance.
def summary(mode, pins, sizes):
    phases = {'prepare-only': ['materializer.prepare'], 'prepare+validate': ['materializer.prepare', 'materializer.validate']}[mode]
    rows = {}
    for phase in phases:
        maps, wholes = {}, {}
        for whole, specs, target in ((False, policy['G7']['map_contexts'], maps), (True, policy['whole_map_contexts'], wholes)):
            for tag, spec in sorted(specs.items()):
                if whole and phase not in spec['required_phases']: continue
                represented = spec['represented_refs'] if whole else {p: policy['G7']['selected_logical_obligations'][p]['sha256'] for p in spec['selected_paths']}
                target[tag] = {'schema': 'promotion_v13_historical_' + ('whole_' if whole else '') + 'map_coverage_v1',
                    'policy_sha256': policy_ref['sha256'], 'operation_tag': tag, 'source_record': dict(spec['source_record']),
                    'logical_map_sha256': spec['logical_map_canonical_sha256'], 'represented_pairs_sha256': sha(canonical(represented)),
                    'represented_count': len(represented), 'complete_represented_coverage': True, 'proof_acceptance': False, 'full_port_complete': False}
        rows[phase] = {'maps': maps, 'whole_maps': wholes,
            'whole_refs': {p: spec['whole']['sha256'] for p, spec in sorted(policy['whole_representations'].items())},
            'post_result_sha256': policy['fixed_post_replay']['expected_result_canonical_sha256'], 'completed': True}
    total = sum(sizes.values())
    return {'schema': 'promotion_v13_historical_representation_summary_v1', 'policy_sha256': policy_ref['sha256'],
        'g7_archive_verified': True, 'phases': rows,
        'accounting': {'schema': 'promotion_v13_shared_operation_budget_accounting_v1', 'physical_file_count': len(pins),
            'physical_bytes': total, 'index_reserved_bytes': 16777216, 'operation_work_reserved_bytes': 0,
            'derived_whole_reserved_bytes': 0, 'charged_bytes': total + 16777216, 'retained_metadata_export_count': 2 * len(phases),
            'retained_accounting_export_count': len(phases), 'poisoned': False, 'active_operation': None,
            'active_scope': None, 'active_phase': None, 'completed_phases': sorted(phases),
            'current_filesystem_identity_claimed': False, 'proof_acceptance': False, 'full_port_complete': False},
        'current_filesystem_identity': False, 'usable_as_origin': False, 'proof_acceptance': False, 'full_port_complete': False}


N = dict(policy['required_physical_base'])
for d in (summary_ref, policy_ref):
    check('fixture source pin consistent', d['path'] not in N or N[d['path']] == d['sha256'])
    N[d['path']] = d['sha256']
S = {p: 0 for p in N}  # FICTIONAL absent payload observations, never an actual census.
S[summary_ref['path']] = len(summary_raw); S[policy_ref['path']] = len(policy_raw)
history_raw = pretty({'fictional_private_fixture': True})
history_ref = {'path': str(O / 'FICTIONAL_HISTORY_NOT_CREATED.json'), 'sha256': sha(history_raw)}
M = {**N, history_ref['path']: history_ref['sha256']}; MS = {**S, history_ref['path']: len(history_raw)}
W = {**M, str(O / 'FICTIONAL_EXTRA_NOT_CREATED.json'): 'a' * 64}; WS = {**MS, str(O / 'FICTIONAL_EXTRA_NOT_CREATED.json'): 7}
inventory = lambda pins, sizes: {p: {'path': p, 'expected_sha256': h, 'identity': {'size': sizes[p]}} for p, h in pins.items()}
NI, WI = inventory(N, S), inventory(W, WS)
original = {'schema': 'persistent_string_promotion_v13_boundary_preparation_v1', 'history_ref': history_ref,
            'complete_input_refs': M, 'historical_representation': summary('prepare-only', M, MS)}
materialized = {'checked_boundary': {'historical_representation': summary('prepare+validate', W, WS)}}
metadata_bytes = {summary_ref['path']: summary_raw, policy_ref['path']: policy_raw}
metadata_calls = []


def metadata_read(descriptor):
    metadata_calls.append(dict(descriptor))
    check('loader reads only source/policy metadata', descriptor['path'] in metadata_bytes)
    raw = metadata_bytes[descriptor['path']]
    need(sha(raw) == descriptor['sha256'], 'fictional authenticated metadata read')
    return raw


fragment.update(hashlib=hashlib, HISTORICAL_SUMMARY_SOURCE=summary_ref, HISTORICAL_SUMMARY_POLICY=policy_ref)
fragment['validate_initial_preparation_summary'](original, N, NI, history_raw, metadata_read)
check('initial loader exactly two metadata reads', len(metadata_calls) == 2)
fragment['validate_writer_summary_metadata'](original, {'input_refs': N}, materialized, W, WI, metadata_read)
check('writer loader exactly two metadata reads', len(metadata_calls) == 4)
check('original provider count has exactly history', original['historical_representation']['accounting']['physical_file_count'] == len(N) + 1)
check('original provider bytes have exactly history', original['historical_representation']['accounting']['physical_bytes'] == sum(S.values()) + len(history_raw))
check('writer provider census has no second history increment', materialized['checked_boundary']['historical_representation']['accounting']['physical_bytes'] == sum(WS.values()))
for label, mutate in (
    ('wrong original charge', lambda a, b: a['historical_representation']['accounting'].__setitem__('charged_bytes', 1)),
    ('wrong final charge', lambda a, b: b['checked_boundary']['historical_representation']['accounting'].__setitem__('charged_bytes', 1)),
    ('bool count', lambda a, b: a['historical_representation']['accounting'].__setitem__('physical_file_count', True)),
    ('missing history accounting', lambda a, b: a['historical_representation']['accounting'].__setitem__('physical_file_count', len(N))),
    ('extra original observation', lambda a, b: a['historical_representation']['accounting'].__setitem__('retained_accounting_export_count', 2)),
    ('missing final observation', lambda a, b: b['checked_boundary']['historical_representation']['accounting'].__setitem__('retained_metadata_export_count', 2)),
    ('unfinished final phase', lambda a, b: b['checked_boundary']['historical_representation']['phases']['materializer.validate'].__setitem__('completed', False)),
    ('extra summary field', lambda a, b: a['historical_representation'].__setitem__('unknown', False)),
    ('bad final post witness', lambda a, b: b['checked_boundary']['historical_representation']['phases']['materializer.validate'].__setitem__('post_result_sha256', '0' * 64)),
    ('missing empty G7 map', lambda a, b: a['historical_representation']['phases']['materializer.prepare']['maps'].pop('archive87576.source_peer_checked')),
    ('wrong whole coverage phase', lambda a, b: b['checked_boundary']['historical_representation']['phases']['materializer.validate']['whole_maps'].__setitem__('mat.portable_decoder_job.recipe_inputs', {})),
    ('origin flag', lambda a, b: a['historical_representation'].__setitem__('usable_as_origin', True))):
    a, b = copy.deepcopy(original), copy.deepcopy(materialized); mutate(a, b)
    refuses('public contract refuses ' + label, lambda a=a, b=b: fragment['validate_writer_summary_metadata'](a, {'input_refs': N}, b, W, WI, metadata_read))
for label, change in (('bool size', True), ('wrong later size', S[summary_ref['path']] + 1)):
    inv = copy.deepcopy(WI); inv[summary_ref['path']]['identity']['size'] = change
    refuses('inventory refuses ' + label, lambda inv=inv: fragment['validate_writer_summary_metadata'](original, {'input_refs': N}, materialized, W, inv, metadata_read))
inv = copy.deepcopy(WI); inv[summary_ref['path']]['expected_sha256'] = '0' * 64
refuses('inventory row binds hash', lambda: fragment['validate_writer_summary_metadata'](original, {'input_refs': N}, materialized, W, inv, metadata_read))
refuses('history exact authenticated bytes', lambda: fragment['validate_initial_preparation_summary'](original, N, NI, history_raw + b' ', metadata_read))
refuses('initial map cannot already contain history', lambda: fragment['validate_initial_preparation_summary'](original, M, inventory(M, MS), history_raw, metadata_read))
refuses('loader cannot substitute source bytes', lambda: fragment['load_metadata_summary'](lambda d: metadata_read(d) + b' ', W))

# Independently construct source-generation metadata; these fake descriptors/jobs
# and templates are in-memory only and have no actual-source clearance authority.
PREFIX = str(O / 'FICTIONAL_SOURCE_DESTINATIONS_NOT_CREATED')
def source_ref(name, raw, table):
    p = PREFIX + '/' + name; table[p] = raw
    return {'path': p, 'sha256': sha(raw)}
false = {'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
selected_sessions = [20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]
metadata = {}
paths = {k: PREFIX + '/' + k for k in builder['PREPARATION_PATHS']}
paths['binding'] += '.json'; paths['selected_history'] += '.json'; paths['acceptance_contract'] += '.json'; paths['acceptance_output'] += '.json'
capture_ref = source_ref('capture_source_directory/prepare.py', b'# fictional source only\n', metadata)
jobs = [{'session_id': s} for s in selected_sessions] + [{'session_id': None}]
binding = {'schema': 'persistent_string_promotion_v8_boundary_bindings_v1', 'input_refs': N,
           'post_disposition_jobs': jobs, 'all_known_control_pids': list(range(9001,9069)), **false}
binding_ref = source_ref('binding.json', pretty(binding), metadata)
hist = {'binding': binding_ref, 'jobs': jobs, 'post_disposition_sessions': selected_sessions,
        'leaders': list(range(1,705)), 'control_pids': list(range(9001,9069)), **false}
hist_ref = source_ref('selected_history.json', pretty(hist), metadata)
contract_fields = ['fixture_field_' + str(i) for i in range(24)]
ac = {'future_record_schema': 'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2',
      'exact_fields': contract_fields, 'future_record_path': paths['acceptance_output'],
      'history_path': paths['destination'] + '/post-disposition-history.json',
      'preparation_result_path': paths['destination'] + '/preparation-result.json',
      'tool_terminal_collection_path': paths['root_launch'] + '/tool-terminal-collection.json', **false}
ac_ref = source_ref('acceptance_contract.json', pretty(ac), metadata)
command = {'schema': 'persistent_string_promotion_boundary_preparation_command_template_v1',
    'argv': ['fixture-python','fixture-1','fixture-2','fixture-3','fixture-4',capture_ref['path'],capture_ref['sha256'],capture_ref['sha256'],None], **false}
command_ref = source_ref('capture_source_directory/command-template.json', pretty(command), metadata)
terminal_ref = source_ref('capture_source_directory/terminal-collection-contract.json', pretty({
    'collection_path': paths['root_launch'] + '/tool-terminal-collection.json',
    'poll_fields': ['tool','arguments','tool_result','recorded_utc'], **false}), metadata)
p = {'schema': 'promotion_v13_core_metadata_consumer_parameters_v1', 'paths': paths,
     'descriptors': {'capture_source': capture_ref, 'command_template': command_ref, 'terminal_contract': terminal_ref,
                     'binding': binding_ref, 'selected_history': hist_ref, 'acceptance_contract': ac_ref},
     'input_count': len(N), 'input_bytes': sum(S.values()), **false}
prep_old = read(*builder['BASELINES']['preparation'])
prep_new, prep_report = builder['build_consumer']('preparation', prep_old, fragment_raw, p, metadata)
check('preparation source generation purely in memory', ast.parse(prep_new) is not None)
check('all original preparation helper bytes identical', all(definitions(prep_new)[k] == v for k, v in definitions(prep_old).items()))
check('exact three strengthened parses', len(prep_report['strengthened_metadata_reads']) == 3)
check('exact same embedded metadata functions', all(definitions(prep_new)[k] == v for k, v in definitions(fragment_raw).items()))
for key in p['descriptors']:
    bad = copy.deepcopy(p); bad['descriptors'][key] = None
    refuses('missing preparation source slot ' + key, lambda bad=bad: builder['build_consumer']('preparation', prep_old, fragment_raw, bad, metadata))

# Execute ONLY each independently selected strengthened parse block with an owned
# dict-backed reader. A previous simulated successful hash cannot authorize later
# changed inventory/history/preparation bytes.
text = prep_new.decode()
inventory_block = text[text.index("inventory_ref=outcome['files']['inventory']"):text.index("\nfor name in('first-pass.jsonl'", text.index('inventory_ref='))] if "\nfor name in('first-pass.jsonl'" in text else text[text.index("inventory_ref=outcome['files']['inventory']"):text.index("\nfor name in", text.index('inventory_ref='))]
history_start = text.index("prepared_ref=outcome['files']['preparation_result']")
history_end = text.index("\nassert set(prepared)", history_start)
history_block = text[history_start:history_end]
for name, block, payloads in (
    ('inventory', inventory_block, {str(Path(paths['attempt'])/'input-inventory.json'): pretty(NI)}),
    ('history/preparation', history_block, {str(Path(paths['destination'])/'post-disposition-history.json'): history_raw,
       str(Path(paths['destination'])/'preparation-result.json'): pretty(original)})):
    expected = {path: sha(raw) for path, raw in payloads.items()}
    outcome_files = {'inventory': {'path': str(Path(paths['attempt'])/'input-inventory.json'), 'sha256': expected.get(str(Path(paths['attempt'])/'input-inventory.json'), '0'*64)},
        'history': {'path': str(Path(paths['destination'])/'post-disposition-history.json'), 'sha256': expected.get(str(Path(paths['destination'])/'post-disposition-history.json'), '0'*64)},
        'preparation_result': {'path': str(Path(paths['destination'])/'preparation-result.json'), 'sha256': expected.get(str(Path(paths['destination'])/'preparation-result.json'), '0'*64)}}
    def run_parse(data):
        def retained_read(path, digest=None):
            raw = data[str(path)]; need(digest is not None and sha(raw)==digest, 'exact late metadata SHA'); return raw
        env = {'A': Path(paths['attempt']), 'D': Path(paths['destination']), 'outcome': {'files': outcome_files},
               'pins': N, 'json': json, 'read': retained_read, 'obj': lambda path,digest=None: json.loads(retained_read(path,digest))}
        exec(compile(block, '<owned-late-metadata-parse>', 'exec'), env)
        return env
    run_parse(payloads); check('bound parse positive ' + name, True)
    for changed_path in payloads:
        altered = dict(payloads); altered[changed_path] += b' '
        refuses('later changed metadata refused ' + changed_path, lambda altered=altered: run_parse(altered))

# Current-base: six exact string values, three functional bindings and three labels.
old_current = read(contract['baselines']['current_base_fragment']['path'], contract['baselines']['current_base_fragment']['sha256'])
a, b = ast.parse(old_current), ast.parse(current_raw)
ca = [n for n in ast.walk(a) if isinstance(n, ast.Constant)]
cb = [n for n in ast.walk(b) if isinstance(n, ast.Constant)]
check('same current-base constant count', len(ca) == len(cb) == 33)
delta = [(x.value,y.value) for x,y in zip(ca,cb) if x.value != y.value]
allowed = {
    'Pinned V10 projection from V12; specialize its one recipe-schema check to V7.': 'Pinned V10 projection from V13; specialize its one recipe-schema check to V8.',
    'persistent_string_promotion_v7_recovery_source_plan_v1': 'persistent_string_promotion_v8_recovery_source_plan_v1',
    'fixed V12 current-plan source': 'fixed V13 current-plan source',
    '<pinned V12 V10 projection with exact V7 schema>': '<pinned V13 V10 projection with exact V8 schema>',
    '520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0': 'b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed',
    'persistent-string-promotion-recovery-gate-source-v12/source_migration.py': 'persistent-string-promotion-recovery-gate-source-v13/source_migration.py'}
check('exact six current-base value changes', dict(delta) == allowed)
for x,y in zip(ca,cb): y.value = x.value
check('all other current-base AST identical', ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False))
migration_path = E/'persistent-string-promotion-recovery-gate-source-v13/source_migration.py'
migration_raw = read(migration_path,'b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed')
current = module(current_raw,'current_base')
current.update(need=need,ref=lambda p,h:{'path':str(p),'sha256':h},E=E,ast=ast,same=lambda x,y:type(x)is type(y)and x==y)
recipe_ref = {'path': PREFIX+'/recipe.json','sha256':'9'*64}
historical = {'resource_contract':{'walltime':300,'memory':123},'driver_sha256':'1'*64,
              'partial_certificate_sha256':'2'*64,'expected_reuse':577,'expected_fresh':117,'preserved':'fictional'}
recipe = {'schema':'persistent_string_promotion_v8_recovery_source_plan_v1','concrete_recipe':{},'command_argv':['fictional'],
    'expected_request':{'sha256':'3'*64},'destinations':{'build':'fictional-build','log':'fictional-log','outer_evidence':'fictional-outer'},
    'resource_contract':historical['resource_contract'],'producer':{'sha256':'1'*64},'baseline_partial_result':{'sha256':'2'*64},
    'expected_reuse':577,'expected_fresh':117}
class Reader:
    def __init__(self, value): self.value=value
    def raw(self, descriptor):
        need(descriptor=={'path':str(migration_path),'sha256':sha(migration_raw)},'exact migration metadata');return migration_raw
    def doc(self, descriptor): need(descriptor==recipe_ref,'exact fictional recipe');return self.value
mat={'ref':lambda name:{'path':str(migration_path),'sha256':sha(migration_raw)}}
plan={'recipe':recipe_ref,'current_recipe':recipe_ref}
answer=current['current_base'](Reader(recipe),mat,plan,historical)
check('current-base preserves historical fields', all(answer[k]==v for k,v in historical.items()))
for key, value in (('resource_contract',{}),('producer',{'sha256':'0'*64}),('baseline_partial_result',{'sha256':'0'*64}),
                   ('expected_reuse',578),('expected_fresh',118),('schema','persistent_string_promotion_v7_recovery_source_plan_v1')):
    bad=copy.deepcopy(recipe);bad[key]=value
    refuses('current-base predicate retained '+key,lambda bad=bad:current['current_base'](Reader(bad),mat,plan,historical))

post_metadata={}
post_paths={key:PREFIX+'/post/'+key for key in builder['POST_PATHS']}
wr=source_ref('writer.py',b'# fictional writer source only\n',post_metadata)
rv=source_ref('writer-root-review.json',pretty({'source_review_passed':True,'blocking_findings':[],'checked_files':{wr['path']:wr['sha256']},**false}),post_metadata)
cmd=source_ref('writer-command.json',pretty({'argv':['x']*5+[wr['path'],wr['sha256'],wr['sha256'],None],**false}),post_metadata)
guard=source_ref('guard-command.json',pretty({'argv':['x']*8+[None],'cwd':str(C.parent.parent),**false}),post_metadata)
terminal=source_ref('writer-terminal.json',pretty(false),post_metadata)
post_p={'schema':'promotion_v13_core_metadata_consumer_parameters_v1','paths':post_paths,
    'descriptors':{'writer':wr,'writer_root_review':rv,'command_template':cmd,'guard_command_template':guard,'terminal_contract':terminal},
    'input_count':None,'input_bytes':None,**false}
post_old=read(*builder['BASELINES']['writer_post'])
post_new,post_report=builder['build_consumer']('writer_post',post_old,fragment_raw,post_p,post_metadata,current_base_fragment=current_raw)
check('writer-post source generation in memory', ast.parse(post_new) is not None)
for name, body in definitions(post_old).items():
    if name not in ('current_base','verify'):check('writer-post definition conserved '+name,definitions(post_new)[name]==body)
new_verify=definitions(post_new)['verify'];old_verify=definitions(post_old)['verify']
normalized=new_verify.replace("    materialized=docs['materialization_result']\n    validated_historical_summary=validate_writer_summary_metadata(original,binding,materialized,pins,docs['inventory'],read.raw)\n    expected_boundary=", "    materialized=docs['materialization_result'];expected_boundary=")
normalized=normalized.replace(",'historical_representation':validated_historical_summary",'')
check('only two reviewed writer verification statements differ',normalized==old_verify)
check('summary validation occurs before exact boundary equality',new_verify.index('validate_writer_summary_metadata(')<new_verify.index('expected_boundary=')<new_verify.index('same(materialized,expected_result)'))
check('both gate freshness checks untouched',post_new.count(b'<=120')==post_old.count(b'<=120')==2)
for name in ('current_base','summary_need','load_metadata_summary','authenticated_inventory_sizes','validate_initial_preparation_summary','validate_writer_summary_metadata'):
    expected=definitions(current_raw)[name]if name=='current_base'else definitions(fragment_raw)[name]
    check('exact post embedded fragment '+name,definitions(post_new)[name]==expected)

result={'schema':'promotion_v13_post_acceptance_integration_independent_review_v1',
    'source_review_passed':True,'blocking_findings':[],'check_count':len(CHECKS),'checks':CHECKS,
    'author_manifest':{'path':str(H/'manifest.json'),'sha256':CHECKED[str(H/'manifest.json')]},
    'author_freeze':{'path':str(H/'freeze.json'),'sha256':CHECKED[str(H/'freeze.json')]},
    'checked_files':dict(sorted(CHECKED.items())),
    'current_base_exact_string_delta':delta,
    'scope':'Pure source transforms and explicitly fictional metadata/helper fixtures; no actual acceptance or payload verification.',
    'allocation_obligations':'Summary module namespaces, repeated fixed-policy JSON decode and inventory/size maps are metadata allocations outside a total Python-heap/RSS proof; all final physical additions and actual phase peaks remain pending.',
    'fictional_candidate_sources_saved':False,'real_provider_called':False,'real_preparation_called':False,
    'actual_acceptance_created':False,'actual_payload_verification_performed':False,
    'final_concrete_sources_cleared':False,'final_physical_selection_complete':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'review.json').open('xb')as stream:stream.write(pretty(result))
print(json.dumps({'source_review_passed':True,'check_count':len(CHECKS),'checked_files':len(CHECKED),
                  'review_sha256':sha((O/'review.json').read_bytes())},sort_keys=True))
