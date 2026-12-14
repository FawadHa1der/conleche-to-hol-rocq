"""Independent source-only review. All generated buffers remain in memory.

The only executed project code is the selected pure static builder and its held
pure planner. Synthetic source clearances exercise the planner without issuing
authority or placing any generated output. No provider/consumer/driver runs.
"""
import ast
import builtins
import copy
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
from unittest.mock import patch

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
E=C/'evidence'
HERE=E/'persistent-string-promotion-v13-next-selection-independent-v1'
AUTHOR=E/'persistent-string-promotion-v13-next-selection-source-v1'
SOURCE={'path':str(AUTHOR/'static.draft01.py'),'sha256':'695e35f4caaa3fe43a9dd710ccc212c19ff1c2ff901013a59a1bea705dae10f7'}
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
checks=[]
rejections=[]
read_pins={}
def ck(v,label):
    if not v: raise AssertionError(label)
    checks.append(label)
def rejected(fn,label):
    try: fn()
    except (ValueError,TypeError,KeyError):
        rejections.append(label)
        checks.append('reject: '+label)
    else: raise AssertionError('accepted: '+label)
def digest(raw): return hashlib.sha256(raw).hexdigest()
def descriptor(path,raw): return {'path':str(path),'sha256':digest(raw)}
def enc(value): return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def read(ref):
    p,h=ref['path'],ref['sha256']
    ck(p.startswith(str(C)+'/') and str(PurePosixPath(p))==p and '..' not in PurePosixPath(p).parts,'finite metadata path '+p)
    raw=Path(p).read_bytes()
    ck(digest(raw)==h,'metadata SHA256 '+p)
    ck(p not in read_pins or read_pins[p]==h,'metadata consistency '+p)
    read_pins[p]=h
    return raw
def literal_assignment(raw,name):
    values=[n.value for n in ast.parse(raw).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets)]
    ck(len(values)==1,'single assignment '+name)
    return ast.literal_eval(values[0])
def deny(*args,**kwargs): raise AssertionError('filesystem/process capability called by pure source')
def guarded(fn):
    with patch.object(builtins,'open',deny),patch.object(io,'open',deny),patch.object(os,'stat',deny),patch.object(os,'lstat',deny),patch.object(os,'system',deny),patch.object(os,'fork',deny):
        return fn()

source=read(SOURCE)
tree=ast.parse(source)
allowed_imports={'ast','copy','datetime','hashlib','json','math','re'}
for node in ast.walk(tree):
    if isinstance(node,ast.Import): ck(all(n.name in allowed_imports for n in node.names),'pure import line '+str(node.lineno))
    if isinstance(node,ast.ImportFrom): ck(node.module=='pathlib' and [n.name for n in node.names]==['PurePosixPath'],'pure path import')
    if isinstance(node,ast.Call):
        name=node.func.id if isinstance(node.func,ast.Name) else node.func.attr if isinstance(node.func,ast.Attribute) else ''
        ck(name not in {'open','read_bytes','read_text','write_bytes','write_text','stat','lstat','exists','exec','eval','compile','__import__','system','run','Popen','fork','unlink','mkdir','rmdir','rename','replace','getenv','time','now','utcnow'},'no I/O/process/clock call '+str(node.lineno)+':'+name)
ck([n.name for n in tree.body if isinstance(n,ast.FunctionDef) and n.name.startswith('build_')]==['build_static'],'only static stage is exported')
mod={'__name__':'independent_static_builder_fixture'}
exec(compile(source,SOURCE['path'],'exec'),mod)
fixed=literal_assignment(source,'FIXED')
ck(fixed==json.loads((AUTHOR/'fixed.json').read_bytes()),'exact author fixed literal manifest')
read_pins[str(AUTHOR/'fixed.json')]=digest((AUTHOR/'fixed.json').read_bytes())
metadata={v['path']:read(v) for v in fixed.values()}
original_metadata=metadata.copy()
(files,report)=guarded(lambda:mod['build_static'](metadata))
again=guarded(lambda:mod['build_static'](metadata))
ck((files,report)==again,'deterministic static outputs/report')
ck(metadata==original_metadata and all(type(v)is bytes for v in metadata.values()),'immutable caller input buffers preserved')
targets=literal_assignment(source,'TARGETS') if False else mod['TARGETS']
ck(set(files)=={targets[k] for k in ('proposal','template','planner')},'exact three held output paths')
ck(all(type(p)is str and type(b)is bytes for p,b in files.items()),'held outputs are bytes only')
ck(all(report[k] is False for k in FALSE) and report['actual_paths_written'] is False,'report carries no execution/proof/full authority')
ck(set(report['checked_source_metadata'])=={fixed[k]['path'] for k in ('plan','final_plan','configuration','declaration','template','proposal','freeze','planner')},'exact eight read inputs; four unrelated future-stage literals are not read')
for p in report['checked_source_metadata']:
    missing=metadata.copy();del missing[p]
    rejected(lambda missing=missing:guarded(lambda:mod['build_static'](missing)),'required input omission '+p)
    corrupted=metadata.copy();corrupted[p]=corrupted[p]+b' '
    rejected(lambda corrupted=corrupted:guarded(lambda:mod['build_static'](corrupted)),'required input hash mismatch '+p)
for bad in (None,[],{1:b''},{str(C/'bad'):bytearray(b'')}):
    rejected(lambda bad=bad:mod['build_static'](bad),'metadata type '+repr(type(bad)))
for raw in (b'{"x":1,"x":2}',b'{"x":{"y":1,"y":2}}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":-Infinity}',b'{"x":1e999}'):
    rejected(lambda raw=raw:mod['strict'](raw),'strict duplicate/nonfinite '+raw.decode())
for p in ('/tmp/foreign.json',str(C)+'/../escape.json',str(C)+'//repeat.json',str(C)+'/.env',str(C)+'/secret.env',str(C)+'/bad\\name',str(C)+'/bad\x00name'):
    rejected(lambda p=p:mod['descriptor']({'path':p,'sha256':'a'*64}),'foreign/noncanonical descriptor '+repr(p))
for ref in ({'path':str(C/'x'),'sha256':'A'*64},{'path':str(C/'x'),'sha256':'a'*63},{'path':str(C/'x'),'sha256':'a'*64,'extra':1}):
    rejected(lambda ref=ref:mod['descriptor'](ref),'malformed closed descriptor '+repr(ref))

oldtemplate=json.loads(metadata[fixed['template']['path']]);oldproposal=json.loads(metadata[fixed['proposal']['path']]);plan=json.loads(metadata[fixed['plan']['path']])
olddecl=json.loads(metadata[fixed['declaration']['path']]);oldconfig=json.loads(metadata[fixed['configuration']['path']])
proposal=json.loads(files[targets['proposal']]);template=json.loads(files[targets['template']])
expected_proposal=copy.deepcopy(oldproposal)
for k,row in plan['proposed_capture_path_changes'].items():
    ck(oldproposal['paths']['capture'][k]==row['old'],'plan prior path '+k)
    expected_proposal['paths']['capture'][k]=row['proposed']
expected_proposal.update(lexical_absence_observed_now_not_reservation_or_runtime_scan=False,existing_path_collisions=None,source_only=True,scope='Held source path proposal only; no current filesystem absence observation or reservation.')
ck(files[targets['proposal']]==enc(expected_proposal),'independent full proposal byte reconstruction')
ck(proposal['paths']['boundary']==oldproposal['paths']['boundary'] and proposal['paths']['writer']==oldproposal['paths']['writer'],'all boundary and writer paths conserved')
ck(proposal['paths']['capture']['DEST']==oldproposal['paths']['capture']['DEST'],'unused capture DEST v10 retained')
ck(proposal['physical_selection_descriptor'] is None and all(proposal[k]is False for k in FALSE),'proposal historical authority fields stay inert')
ck(proposal['lexical_absence_observed_now_not_reservation_or_runtime_scan']is False and proposal['existing_path_collisions']is None,'historical absence census not falsely advanced')
expected_template=copy.deepcopy(oldtemplate)
expected_template['known_source_anchors']['root_paths_proposal']=descriptor(targets['proposal'],files[targets['proposal']])
expected_template['known_source_anchors'].update(copy.deepcopy(plan['retain_old_selected_authority_aliases']))
expected_template['known_source_anchors']['syntax_candidate_freeze']=fixed['freeze']
expected_template['explicit_source_map_closures']+=copy.deepcopy(plan['retain_old_planner_shallow_maps'])
ck(files[targets['template']]==enc(expected_template),'independent full pending-template byte reconstruction')
ck(len(plan['retain_old_selected_authority_aliases'])==6,'six predecessor aliases retained')
ck([r['declared_count'] for r in plan['retain_old_planner_shallow_maps']]==[74,78],'old74/78 shallow map authorities retained')
ck(template['history']=={'authoritative_history_issued':False,'controls':68,'genuine_null_session_preserved':True,'jobs':13,'leaders':704},'13-job history is unchanged and failed capture is not added')
ck(template['phase_equations']==oldtemplate['phase_equations'] and template['limits']==oldtemplate['limits'],'all H/K/R phase equations and limits conserved')
ck(len(template['pending_pre_selection_descriptors'])==6 and all(v is None for v in template['pending_pre_selection_descriptors'].values()),'all six current source/role slots remain NULL')
ck(len(metadata[fixed['freeze']['path']])==937,'mandatory freeze exact 937 bytes')

# Independent replacement comparison, without calling the builder replacement helper.
oldplanner=metadata[fixed['planner']['path']]
oldtree=ast.parse(oldplanner);newtree=ast.parse(files[targets['planner']])
oldnode=[n for n in oldtree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name)and t.id=='TEMPLATE' for t in n.targets)][0]
newnode=[n for n in newtree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name)and t.id=='TEMPLATE' for t in n.targets)][0]
ck(ast.literal_eval(newnode.value)==descriptor(targets['template'],files[targets['template']]),'planner uses exact newly derived template descriptor')
def source_span(raw,node):
    lines=raw.splitlines(keepends=True)
    return sum(map(len,lines[:node.lineno-1]))+node.col_offset,sum(map(len,lines[:node.end_lineno-1]))+node.end_col_offset
a,b=source_span(oldplanner,oldnode.value);c,d=source_span(files[targets['planner']],newnode.value)
ck(oldplanner[:a]==files[targets['planner']][:c] and oldplanner[b:]==files[targets['planner']][d:],'all planner bytes outside TEMPLATE value are identical')
oldnode.value=ast.Constant(value='one-reviewed-slot');newnode.value=ast.Constant(value='one-reviewed-slot')
ck(ast.dump(oldtree,include_attributes=False)==ast.dump(newtree,include_attributes=False),'all planner AST outside TEMPLATE value identical')

# Independent finite reconstruction and held planner exercise. These JSON records
# are synthetic test fixtures only and are never written or issued as authority.
known=template['known_source_anchors']
known_metadata={v['path']:(files[v['path']] if v['path']in files else read(v)) for v in known.values()}
projection=json.loads(known_metadata[known['base_projection']['path']]);policy=json.loads(known_metadata[known['policy']['path']])
ck(projection['physical_input_refs']==policy['required_physical_base'] and len(projection['physical_input_refs'])==15311,'unchanged full 15311 fixed physical base')
active={p:digest(b) for p,b in files.items()}
base_pins={};base_origins={}
def merge(pins,origin,addition,label):
    for p,h in addition.items():
        if p in pins and pins[p]!=h: raise AssertionError('independent map conflict: '+p)
        pins[p]=h;origin.setdefault(p,[]).append(label)
merge(base_pins,base_origins,projection['physical_input_refs'],'fixed_physical_projection')
merge(base_pins,base_origins,{v['path']:v['sha256'] for v in known.values()},'fixed_static_anchor')
map_records={}
for row in template['explicit_source_map_closures']:
    record=json.loads(known_metadata[row['descriptor']['path']]);map_records[row['role']]=record
    ck(len(record['checked_files'])==row['declared_count'],'exact unchanged shallow count '+row['role'])
    merge(base_pins,base_origins,record['checked_files'],row['role']+'.checked_files')
downstream={k:oldconfig['pending_pre_selection_descriptors'][k] for k in ('downstream_component_peer','downstream_component_root')}
downstream_metadata={v['path']:read(v) for v in downstream.values()}
for k,v in downstream.items():
    merge(base_pins,base_origins,{v['path']:v['sha256']},'unchanged_pending_downstream')
    merge(base_pins,base_origins,json.loads(downstream_metadata[v['path']])['checked_files'],k+'.checked_files')
merge(base_pins,base_origins,active,'three_derived_static_outputs')
ck(all(base_pins.get(p)==h for p,h in olddecl['input_refs'].items()),'all original 15714 path/hash pairs retained before resolving three fresh authority slots')
ck(base_pins[fixed['freeze']['path']]==fixed['freeze']['sha256'],'missing mandatory freeze added to physical selection')
added_baseline={p:h for p,h in base_pins.items() if p not in olddecl['input_refs']}
ck(set(added_baseline)==set(active)|{fixed['freeze']['path']},'only freeze and three new static outputs added before current authorities')
ck(len(base_pins)==15718,'finite baseline 15718 before new planner root/peer/role authority')
ck(fixed['declaration']['path'] not in base_pins and fixed['plan']['path'] not in base_pins and SOURCE['path'] not in base_pins,'offline declaration/path plan/builder do not implicitly enter active closure')

planner={'__name__':'independent_held_planner_fixture'}
exec(compile(files[targets['planner']],targets['planner'],'exec'),planner)
fixture_root=str(HERE/'unissued-held-planner-root.json');fixture_peer=str(HERE/'unissued-held-planner-peer.json');fixture_role=str(HERE/'unissued-held-role.json')
def fixture(changer=None,raw_changer=None):
    peer={'schema':'UNISSUED_TEST_FIXTURE','source_review_passed':True,'blocking_findings':[],'checked_files':copy.deepcopy(active),**FALSE}
    root={'schema':'UNISSUED_TEST_FIXTURE','issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':copy.deepcopy(active),**FALSE}
    if changer: changer(root,peer)
    peer_raw=enc(peer)
    if raw_changer: peer_raw=raw_changer(peer_raw)
    peer_ref=descriptor(fixture_peer,peer_raw)
    root.setdefault('independent_source_review',peer_ref)
    root_raw=enc(root);role_raw=b'{"UNISSUED_TEST_FIXTURE":true}\n'
    conf=copy.deepcopy(template)
    conf['pending_pre_selection_descriptors']={**downstream,'selection_assembler_source':descriptor(targets['planner'],files[targets['planner']]),'selection_assembler_source_root':descriptor(fixture_root,root_raw),'selection_assembler_source_peer':peer_ref,'role_specific_pre_selection_static_contract':descriptor(fixture_role,role_raw)}
    supplied={**known_metadata,**downstream_metadata,targets['template']:files[targets['template']],targets['planner']:files[targets['planner']],fixture_root:root_raw,fixture_peer:peer_raw,fixture_role:role_raw}
    return conf,supplied
conf,supplied=fixture()
declaration=guarded(lambda:planner['derive_declared_selection'](conf,supplied))
ck(declaration['file_count']==15721,'map3 synthetic authority fixture count is 15721; actual authority maps still pending')
ck(all(declaration['input_refs'].get(p)==h for p,h in olddecl['input_refs'].items()),'held planner retains every original 15714 pair')
ck(all(declaration['input_refs'].get(p)==h for p,h in active.items()),'all three active output pins are selected')
expected_pins=dict(base_pins)
expected_pins.update({v['path']:v['sha256'] for v in conf['pending_pre_selection_descriptors'].values()})
ck(declaration['input_refs']==dict(sorted(expected_pins.items())),'independent exact full map equals held planner result')
ck(all(declaration[k]is False for k in FALSE) and declaration['physical_bytes']is None and declaration['generated_history']is None,'pure declaration supplies no observation or authority')
def run(changer=None,raw_changer=None):
    config,buffers=fixture(changer,raw_changer)
    return guarded(lambda:planner['derive_declared_selection'](config,buffers))
for side in ('root','peer'):
    for flag in ('source_review_passed',*FALSE):
        def mutate(root,peer,side=side,flag=flag): (root if side=='root'else peer)[flag]=False if flag=='source_review_passed'else True
        rejected(lambda mutate=mutate:run(mutate),'rehashed '+side+' invalid '+flag)
    def blockers(root,peer,side=side): (root if side=='root'else peer)['blocking_findings']=['blocked']
    rejected(lambda blockers=blockers:run(blockers),'rehashed '+side+' blocker')
    def omitted(root,peer,side=side): del (root if side=='root'else peer)['checked_files'][targets['planner']]
    rejected(lambda omitted=omitted:run(omitted),'rehashed '+side+' missing exact planner source')
rejected(lambda:run(lambda root,peer:root.update(issuer='peer')),'rehashed foreign root issuer')
rejected(lambda:run(lambda root,peer:root.update(independent_source_review={'path':fixture_peer,'sha256':'0'*64})),'rehashed incorrect root peer join')
for raw_change,label in ((lambda b:b[:-2]+b',"source_review_passed":true}\n','duplicate source flag'),(lambda b:b[:-2]+b',"extra":NaN}\n','nonfinite extra'),(lambda b:b[:-2]+b',"extra":1e999}\n','overflow extra')):
    rejected(lambda raw_change=raw_change:run(raw_changer=raw_change),'rehashed semantic JSON '+label)
logical=next(iter(policy['G7']['selected_logical_obligations']))
for p in (logical,proposal['paths']['capture']['SELF'],proposal['paths']['capture']['BINDING'],proposal['paths']['writer']['REQUEST'],proposal['paths']['capture']['DEST']+'/future.json',str(C)+'/../foreign.json'):
    def add(root,peer,p=p): peer['checked_files'][p]='a'*64
    rejected(lambda add=add:run(add),'rehashed forbidden logical/future/output/noncanonical '+p)
def conflict(root,peer): peer['checked_files'][fixed['freeze']['path']]='0'*64
rejected(lambda:run(conflict),'rehashed path/hash conflict with mandatory freeze')
for limit,success in ((16383,True),(16384,False)):
    def fill(root,peer,limit=limit):
        for i in range(limit-15721):peer['checked_files'][str(HERE/('held-count-fixture-'+str(i)))]=digest(str(i).encode())
    if success:ck(run(fill)['file_count']==limit,'initial planner allows 16383 with one H slot')
    else:rejected(lambda:run(fill),'initial planner rejects 16384 leaving no H slot')
ck(template['phase_equations']['captured_preparation']=='S_C disjoint-union H' and template['phase_equations']['boundary']=='S_B = U disjoint-union K' and template['phase_equations']['writer']=='S_W = U disjoint-union K disjoint-union R','distinct generated H and later K/R obligations retained')

result={'schema':'promotion_v13_retry_static_builder_independent_review_v1','issuer':'independent-source-review-agent','source_review_passed':True,'blocking_findings':[],'source':SOURCE,'check_count':len(checks),'semantic_rejection_count':len(rejections),'checks':checks,'semantic_rejections':rejections,'checked_files':{SOURCE['path']:SOURCE['sha256']},'offline_checked_source_metadata':dict(sorted(read_pins.items())),'held_output_descriptors':{p:{'sha256':digest(b),'bytes':len(b)} for p,b in sorted(files.items())},'active_concrete_planner_clearance_issued':False,'proposed_active_concrete_planner_checked_files':dict(sorted(active.items())),'finite_old15714_monotonicity_verified':True,'finite_baseline_count_before_three_new_authorities':15718,'synthetic_map3_fixture_count':15721,'synthetic_authority_records_written':False,'required_concrete_next_stage':'Root places and authenticates exact three outputs; independent concrete planner clearance then checks those three pins, with this offline audit separately bound. Root subsequently issues actual source root/role records.','offline_source_map_separation':'Actual planner consumes TEMPLATE, known anchors, six resolved slots, exact named shallow maps, and all four current source-review checked_files maps. It does not recursively follow arbitrary nested/offline audit descriptors. Strict source-review predicates demand the planner source in both maps; this three-output map additionally binds the derived template and proposal.','current_role_contract_and_complete_selection_still_pending':True,'initial_SC_maximum_with_H':16383,'later_U_maximum_with_K_R':16382,'necessary_SC_maximum_before_H_K_R_and_other_U':16381,'complete_final_U_K_R_admitted':False,'ordinary_history_jobs':13,'actual_target_paths_written':False,'actual_capture_or_provider_or_consumer_executed':False,'payload_stat_or_current_absence_observed':False,'scope_exclusions':['Unused full build.draft01 future driver/binder/capture stages are not cleared.','No claim of complete dynamic MAT/provider closure.','No concrete role/source authority or operational admission is issued.'],**FALSE}
HERE.mkdir(exist_ok=True)
(HERE/'review-static.json').write_bytes(enc(result))
print(json.dumps({'review':str(HERE/'review-static.json'),'sha256':digest(enc(result)),'checks':len(checks),'semantic_rejections':len(rejections),'offline_pins':len(read_pins),'source_only':True,**FALSE},sort_keys=True))
