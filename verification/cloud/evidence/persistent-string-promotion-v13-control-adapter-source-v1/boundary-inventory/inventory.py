"""Finite source-only inventory for held V13 boundary control successors.

Reads only the explicit source/JSON metadata list. Never imports, compiles or
executes an operational consumer and never follows declared payload maps.
"""
import ast,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-v13-control-adapter-source-v1/boundary-inventory'
P='persistent-string-promotion-'
FILES={
 'issuer':E/(P+'final-boundary-review-root-launch-v8/issue-capsule.py'),
 'confirmer':E/(P+'final-boundary-review-root-launch-v8/confirm-boundary.py'),
 'previous_transform':E/(P+'final-boundary-review-root-launch-source-v8/adapt.py'),
 'capsule_template':E/(P+'final-boundary-review-source-v6/capsule-template.json'),
 'command_template':E/(P+'final-boundary-review-source-v6/command-template.json'),
 'terminal_contract':E/(P+'final-boundary-review-source-v6/terminal-collection-contract.json'),
 'boundary_driver':E/(P+'final-boundary-review-source-v6/review.py'),
 'root_companion_source_review':E/(P+'final-boundary-root-companions-root-review-v8/review.py'),
 'root_companion_review':C/(P+'final-boundary-root-companions-root-source-review-v8.json'),
 'companion_peer_review':E/(P+'final-boundary-review-launch-independent-source-v8/review.json'),
 'boundary_root_review':C/(P+'final-boundary-review-root-source-review-v6.json'),
 'actual_metadata_reviewer':E/(P+'v7-launch-actual-metadata-independent-v1/review.py'),
 'root_paths':E/(P+'v13-root-path-proposal-v1/paths.json'),
}
EXPECTED={'root_paths':'bd36b9ea0041cd2ceedac014f20bec0a0d1c0337fd6606e57f6b4eb1ccc58f86','boundary_driver':'23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68'}
def sha(b):return hashlib.sha256(b).hexdigest()
def encode(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
inputs={};texts={};checks=[]
def need(value,label):
 if not value:raise ValueError(label)
 checks.append(label)
for role,p in FILES.items():
 s=p.lstat();need(p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20,'bounded exact metadata '+role)
 b=p.read_bytes();a=p.lstat();need((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns),'stable metadata '+role)
 d=sha(b);need(role not in EXPECTED or d==EXPECTED[role],'expected fixed hash '+role)
 inputs[role]={'path':str(p),'sha256':d,'bytes':len(b)};texts[role]=b.decode()
paths=json.loads(texts['root_paths'])['paths']
need(paths['boundary']['HERE']==str(E/(P+'final-boundary-review-source-v7')),'proposed boundary source directory')
need(paths['writer']['BOUNDARY_COLLECTION']==str(E/(P+'final-boundary-review-root-launch-v9/tool-terminal-collection.json')),'proposed boundary root launch directory')
maps={
 P+'final-boundary-review-source-v6':P+'final-boundary-review-source-v7',
 P+'final-boundary-review-root-launch-v8':P+'final-boundary-review-root-launch-v9',
 P+'boundary-selection-v9-draft/boundary-bindings.draft.json':P+'boundary-selection-v10-draft/boundary-bindings.draft.json',
 P+'boundary-bindings-v7/preparation-result.json':P+'boundary-bindings-v10/preparation-result.json',
 P+'boundary-preparation-root-actual-acceptance-v7.json':P+'boundary-preparation-root-actual-acceptance-v8.json',
 P+'final-boundary-review-root-source-review-v6.json':P+'final-boundary-review-root-source-review-v7.json',
 P+'boundary-preparation-root-source-review-v8.json':P+'boundary-preparation-root-source-review-v9.json',
 P+'final-absence-root-source-review-v6.json':P+'final-absence-root-source-review-v7.json',
 P+'gate-materialization-root-source-review-v5.json':P+'gate-materialization-root-source-review-v6.json',
 P+'final-boundary-review-root-capsule-v8.json':P+'final-boundary-review-root-capsule-v9.json',
 P+'final-boundary-review-v8':P+'final-boundary-review-v9',
 P+'boundary-bindings-v7/root-one-shot-gate.json':P+'boundary-bindings-v10/root-one-shot-gate.json',
 P+'gate-materialization-v8':P+'gate-materialization-v9',
 P+'gate-materialization-root-request-v8.json':P+'gate-materialization-root-request-v9.json',
 P+'final-boundary-review-root-actual-acceptance-v8.json':P+'final-boundary-review-root-actual-acceptance-v9.json',
}
roles={}
for role in ('issuer','confirmer'):
 t=ast.parse(texts[role])
 constants=[n for n in ast.walk(t)if isinstance(n,ast.Constant)and type(n.value)is str]
 paths_edits=[{'line':n.lineno,'before':n.value,'after':maps[n.value]}for n in constants if n.value in maps]
 hashes=[{'line':n.lineno,'old_sha256':n.value}for n in constants if len(n.value)==64 and all(c in '0123456789abcdef'for c in n.value)]
 defs={n.name:{'line':n.lineno,'end_line':n.end_lineno,'source_sha256':sha(ast.get_source_segment(texts[role],n).encode())}for n in t.body if isinstance(n,ast.FunctionDef)}
 assignments=[{'line':n.lineno,'source':ast.get_source_segment(texts[role],n)}for n in t.body if isinstance(n,ast.Assign)]
 roles[role]={'source':inputs[role],'proposed_fixed_path_literal_edits':sorted(paths_edits,key=lambda v:(v['line'],v['before'])),'all_existing_hash_literal_locations':sorted(hashes,key=lambda v:v['line']),'function_definitions':defs,'top_level_assignment_locations':assignments}
need(len(roles['issuer']['function_definitions'])==6,'issuer exact six helper definitions')
need(len(roles['confirmer']['function_definitions'])==5,'confirmer exact five helper definitions')
issuer=texts['issuer'];confirmer=texts['confirmer']
for needle in ["len(children)<=32","len(pins)+2<=16384","total<2*2**30","s.st_size<=256*2**20","assert len(template)==20","for folder in (E/'persistent-string-promotion-boundary-preparation-root-launch-v9',E/'persistent-string-promotion-final-absence-root-launch-v7')"]:
 need(needle in issuer,'issuer predicate retained '+needle)
for needle in ["128*2**20 if p == A/'physical-capture.json' else 64*2**20","assert len(record)==10","len(report)==19","report['checked_files'],pins","expected_count=selection['input_count_without_capsule_report']+1","expected_bytes=selection['stat_bytes_without_capsule_report']+len(raw(capsulep))","ns['validate_collection'](adapted,argv,outcome)"]:
 need(needle in confirmer,'confirmer predicate retained '+needle)
need('historical_representation'not in confirmer,'confirmer has no new summary-copy authority')
templates={k:json.loads(texts[k])for k in ('capsule_template','command_template','terminal_contract')}
need(len(templates['capsule_template'])==20,'exact20-field capsule template')
need(len(templates['command_template']['argv'])==9 and templates['command_template']['argv'][-1]is None,'exact9-argument command template with one final null')
need(len(templates['terminal_contract']['collection_fields'])==11,'full11 terminal collection')
report={
 'schema':'promotion_v13_boundary_control_successor_source_inventory_v1',
 'source_inventory':inputs,'roles':roles,
 'templates':{
  'capsule_template':{'source':inputs['capsule_template'],'schema_unchanged':templates['capsule_template']['schema'],'exact_field_count':20,'future_binding_rule':'Retarget only explicit paths; source/root-source/binding descriptors become exact once generated, other actual capture/scan descriptors remain null in the pre-actual template. Root capsule issuance later requires all descriptor SHA256s and accepted capture/scan joins.'},
  'command_template':{'source':inputs['command_template'],'schema_unchanged':templates['command_template']['schema'],'inert_changes':['argv[5] source path','argv[6] and argv[7] same final source hash','capsule_path'],'preserve':['argv[0:5] exact authenticated Python launcher','argv[8] null until actual capsule hash','cwd','all false authority flags']},
  'terminal_contract':{'source':inputs['terminal_contract'],'schema_unchanged':templates['terminal_contract']['schema'],'inert_changes':['collection_path to root-launch-v9/tool-terminal-collection.json','outcome_path to final-boundary-review-v9/outcome.json'],'preserve':['full11 collection','all real start/poll/terminal returns and UTC metadata','exact successful outcome fields and file keys','schema-only historical collection adapter','exact fixed post validator35d7fcf7']}},
 'pending_bindings':[
 'All new binding/preparation/capture actual/scan actual/boundary root/capture root/writer root/template SHA256s must be supplied from authentic later artifacts; none can be inferred from a predecessor.',
 'Absence actual-acceptance path and fresh scan root-launch directory are not fully fixed by the root path proposal; require explicit parameters and exact collector/root contracts.',
 'Preparation root-launch directory successor requires explicit parameter; do not infer it by arbitrary numeric replacement.',
 'Collector root-source-review-v7 is already known but must be supplied with its exact root descriptor, not derived from a basename.',
 'Full U closure must explicitly include new configuration, source-resolution, capture controls, and necessary core2 metadata adapter source/review controls; existing issuer only expands its named shallow review maps and two bounded direct directories. Nested descriptor-shaped JSON never adds leaves implicitly.'],
 'conservation_scope':{
  'literal_transform_feasible_for_existing_roles':True,
  'issuer_helpers_can_remain_byte_identical':True,
  'confirmer_helpers_can_remain_byte_identical':True,
  'confirmer_current_journal_exception_preserved_by_A_retarget':True,
  'full_new_U_closure_proven_by_literal_retarget_alone':False,
  'new_role_map_or_direct_directory_additions_require_explicit_reviewed_transform':True,
  'no_new_preparation_schema_check_needed_in_confirmer':'The confirmer validates the reviewed boundary terminal, complete physical metadata and leaders/control/session joins; the V13 boundary implementation performs summary comparison. It must not copy an unvalidated summary into a new expected object.'},
 'independent_actual_metadata_adapter':{
  'source':inputs['actual_metadata_reviewer'],
  'not_a_reusable_generic_runner':True,
  'successor_needs_actual_parameters':['boundary/writer/post sessions and exact poll counts','boundary/writer actual counts and byte sums','boundary leaders704/controls68/positive sessions12; exact13-job history including null','root acceptance/request/result/source joins','new output/source directories'],
  'preserve':['all11 fields and exact argv/template relationship','strict successful byte-identical stdout','full retained first/second journals and physical identity closure','128MiB exception only current boundary physical journal','120-second gate issuance window','no proof or fresh absence authority'],
  'reuse_warning':'Do not globally replace old numbers or import/execute this audit before actual terminals exist. Re-derive independent actual review from exact new records; no fictional sessions/terminals.'},
 'allocation_obligations':['Physical aggregate<=2GiB, leaf<=256MiB, file slots<=16384 remain unchanged.','Necessary provider physical max1947615720 is a separate phase-admission obligation; original issuer total<2GiB alone cannot establish it.','Issuer loaded metadata and confirmer parsed maps plus summary/bootstrap objects are outside the provider representation buffer charge and require separate phase/RSS analysis.','No full Python heap bound is claimed.'],
 'checks':checks,'check_count':len(checks),
 'operational_entrypoints_executed':False,'runtime_controls_created':False,'payload_contents_read':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
outputs={'inventory.json':encode(report)}
source=Path(__file__).read_bytes()
manifest={'schema':'promotion_v13_boundary_control_source_inventory_manifest_v1','inputs':{v['path']:v['sha256']for v in inputs.values()},'source':{'path':str(Path(__file__)),'sha256':sha(source)},'outputs':{str(H/n):sha(b)for n,b in outputs.items()},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
outputs['manifest.json']=encode(manifest)
for name,b in outputs.items():
 with(H/name).open('xb')as f:f.write(b)
print(json.dumps({'inventory':{'path':str(H/'inventory.json'),'sha256':sha(outputs['inventory.json'])},'manifest_sha256':sha(outputs['manifest.json']),'source_files':len(inputs),'check_count':len(checks),'issuer':inputs['issuer'],'confirmer':inputs['confirmer'],'runtime_admission':False,'full_port_complete':False},sort_keys=True))
