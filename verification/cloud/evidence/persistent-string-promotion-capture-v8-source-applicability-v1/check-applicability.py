"""Source/metadata and owned fictional predicate checks; no runtime entrypoint or scan."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path,PurePosixPath
H=Path(__file__).resolve().parent;E=H.parent;C=E.parent
PINS={
    'writer':(E/'persistent-string-promotion-gate-materialization-source-v3/materialize.py','9847b8bd2c0b364cb9a1580fa7aa763074f0eec42aa5d985d1fbfb5863de7d92'),
    'writer_root':(C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json','8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157'),
    'collector':(E/'persistent-string-promotion-final-absence-source-v5/collector.py','ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4'),
    'collector_root':(C/'persistent-string-promotion-final-absence-root-source-review-v5.json','f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206'),
    'historical_contract':(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json','f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c'),
    'selected_contract':(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json','1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d'),
    'recovery':(E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685'),
    'post':(E/'persistent-string-promotion-gate-materialization-root-launch-v6/review-writer.py','7c8115a46629987a984115b980b5b05fd27e707929825efb071e15c9f55e41d0'),
    'post_root':(C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v6.json','36927c5e212e37dccb47e2d9f1602bc814f33f74223f222e197f55a140d20070'),
}
checks=[];checked={}
def check(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def reject(call,label):
    try:call()
    except (ValueError,KeyError,TypeError):checks.append(label);return
    raise AssertionError('accepted hostile fictional fixture '+label)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ref(path,sha):return{'path':str(path),'sha256':sha}
def read(path,sha):
    path=Path(path);check(path.is_file()and not path.is_symlink()and path.stat().st_size<=16*2**20,'finite source/metadata file '+str(path))
    raw=path.read_bytes();check(digest(raw)==sha,'exact source/metadata SHA '+str(path));checked[str(path)]=sha;return raw
raws={key:read(*value)for key,value in PINS.items()}
old,new=json.loads(raws['historical_contract']),json.loads(raws['selected_contract'])
check(set(old)==set(new),'acceptance contract field domain identical')
check([key for key in old if old[key]!=new[key]]==['tool_terminal_collection_path'],'only acceptance collection path changes')
check(old['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v7/tool-terminal-collection.json'),'historical V7 collection remains explicit')
check(new['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v8/tool-terminal-collection.json'),'selected V8 collection explicit')
check(new['future_record_path']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json')and new['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','acceptance V6 path and V2 schema unchanged')
check(new['history_path']==str(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json')and new['preparation_result_path']==str(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'),'prepared result and history V6 unchanged')
for key in ('writer_root','collector_root'):
    value=json.loads(raws[key]);source=key.removesuffix('_root')
    check(value['current_acceptance_contract']==ref(*PINS['historical_contract']),'frozen '+key+' current contract field is historical V7')
    check(value['source']==ref(*PINS[source])and value['checked_files'][str(PINS[source][0])]==PINS[source][1],'immutable '+key+' pins exact unchanged source')
    check(value['source_review_passed']is True and value['blocking_findings']==[]and value['proof_acceptance']is value['full_port_complete']is False,'existing '+key+' source-only review remains exact')
scopes={}
for key in ('writer','collector','post'):
    raw=raws[key];tree=ast.parse(raw);strings={n.value for n in ast.walk(tree)if isinstance(n,ast.Constant)and type(n.value)is str}
    check('current_acceptance_contract'not in strings,key+' runtime source never selects root current_acceptance_contract field')
    check(all(value not in strings for value in (str(PINS['historical_contract'][0]),PINS['historical_contract'][1],str(PINS['selected_contract'][0]),PINS['selected_contract'][1])),key+' runtime source embeds neither historical nor selected external contract descriptor')
    scope={'__name__':'_source_applicability_definitions_'+key,'__file__':str(PINS[key][0])}
    exec(compile(raw,str(PINS[key][0]),'exec',dont_inherit=True,optimize=0),scope);scopes[key]=scope
w,c=scopes['writer'],scopes['collector']
check(str(w['PREPARATION_ACCEPTANCE'])==new['future_record_path']and str(w['HISTORY'])==new['history_path']and str(c['PREPARED'])==new['preparation_result_path']and str(c['HISTORY'])==new['history_path'],'all unchanged operational acceptance/history/result bindings match V8 contract')
selected_names={'need','exact','same','utc','ref','flags'}
nodes=[n for n in ast.parse(raws['recovery']).body if isinstance(n,ast.FunctionDef)and n.name in selected_names]
check({n.name for n in nodes}==selected_names,'only exact six pure recovery utility definitions selected')
r={'datetime':datetime,'json':json,'re':re,'Path':PurePosixPath}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned pure recovery utilities>','exec',dont_inherit=True,optimize=0),r)
def fictional(path,label):return ref(path,digest(('owned-fictional-'+label).encode()))
required={str(PINS['writer'][0]):PINS['writer'][1],str(w['MATERIALIZER']):w['MATERIALIZER_SHA'],str(w['MATERIALIZER_REVIEW']):w['MATERIALIZER_REVIEW_SHA']}
for contract in (ref(*PINS['historical_contract']),ref(*PINS['selected_contract'])):
    review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'checked_files':dict(required),'current_acceptance_contract':contract}
    w['source_review'](review,required,'owned fictional writer applicability')
    check(True,'real writer source_review accepts same source pins independent of external contract selection '+contract['sha256'][:8])
prepared={'history_ref':fictional(new['history_path'],'history')}
request={'capsule':fictional(w['CAPSULE'],'capsule'),'independent_boundary_review':fictional(w['REPORT'],'report')}
capsule={'original_preparation':fictional(new['preparation_result_path'],'prepared'),'preparation_collection':fictional(new['tool_terminal_collection_path'],'V8collection')}
acceptance={key:False for key in w['PREPARATION_ACCEPTANCE_FIELDS'].split()}
acceptance.update(schema=new['future_record_schema'],issuer='root',recorded_utc='2000-01-01T00:00:00+00:00',preparation_result=capsule['original_preparation'],history=prepared['history_ref'],tool_terminal_collection=capsule['preparation_collection'],actual_tool_session=None,actual_tool_terminal_exit_code=0,input_count=1,input_bytes_per_pass=1,complete_input_count_with_history=2)
for key in ('actual_tool_terminal_collected','actual_full_preparation_accepted','exact_reviewed_dispatch_and_full_collection_verified','both_complete_input_pass_journals_verified'):acceptance[key]=True
acceptance['checked_files']={value['path']:value['sha256']for value in (acceptance['preparation_result'],acceptance['history'],acceptance['tool_terminal_collection'])}
boundary={'schema':'persistent_string_promotion_final_boundary_root_terminal_acceptance_v1','issuer':'root','recorded_utc':'2000-01-01T00:00:00+00:00','capsule':request['capsule'],'independent_boundary_review':request['independent_boundary_review'],'tool_terminal_collection':fictional(w['BOUNDARY_COLLECTION'],'boundarycollection'),'actual_tool_terminal_reviewed':True,'actual_boundary_terminal_accepted':True,'proof_acceptance':False,'full_port_complete':False}
before=copy.deepcopy((request,capsule,prepared,acceptance,boundary))
w['validate_attestations'](request,capsule,prepared,acceptance,boundary)
check(True,'real writer validate_attestations accepts owned fictional V8 capture collection at unchanged V6 acceptance/result/history paths')
check((request,capsule,prepared,acceptance,boundary)==before,'writer attestation fixture inputs unchanged')
for field,value in (('tool_terminal_collection',fictional(old['tool_terminal_collection_path'],'oldcollection')),('history',fictional(new['history_path'],'wronghistory')),('actual_tool_terminal_exit_code',True),('actual_full_preparation_accepted',False),('proof_acceptance',True)):
    bad=copy.deepcopy(acceptance);bad[field]=value
    reject(lambda bad=bad:w['validate_attestations'](request,capsule,prepared,bad,boundary),'real writer refuses mismatched or weakened V8 attestation '+field)
bad=copy.deepcopy(acceptance);bad['checked_files'].pop(capsule['preparation_collection']['path'])
reject(lambda:w['validate_attestations'](request,capsule,prepared,bad,boundary),'real writer requires exact selected V8 collection in checked evidence')
collector_required={str(PINS['collector'][0]):PINS['collector'][1],**c['SOURCE_PINS']}
activation={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':'2000-01-01T00:00:00+00:00','source':ref(*PINS['collector']),'root_source_review':fictional(c['ROOT_REVIEW'],'collectorreview'),'prepared_result':fictional(c['PREPARED'],'prepared'),'actual_preparation_accepted':True,'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False}
now=datetime.datetime(2000,1,1,tzinfo=datetime.timezone.utc)
for contract in (ref(*PINS['historical_contract']),ref(*PINS['selected_contract'])):
    review={'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'checked_files':dict(collector_required),'current_acceptance_contract':contract}
    def checked_review(path,digest):
        check(str(path)==activation['root_source_review']['path']and digest==activation['root_source_review']['sha256'],'collector only requests exact fictional root source review');return encode(review)
    before=copy.deepcopy((activation,review));result=c['validate_activation'](activation,PINS['collector'][1],checked_review,json.loads,r,now)
    check(result==activation['prepared_result'],'real collector activation returns same preparedV6 descriptor for '+contract['sha256'][:8])
    check((activation,review)==before,'collector activation fixture inputs unchanged')
for field,value in (('prepared_result',fictional(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json','wrongprepared')),('actual_preparation_accepted',False),('no_intervening_command_jobs',False),('issued_utc','1999-12-31T23:57:00+00:00'),('proof_acceptance',True)):
    bad=copy.deepcopy(activation);bad[field]=value
    reject(lambda bad=bad:c['validate_activation'](bad,PINS['collector'][1],lambda p,d:encode(review),json.loads,r,now),'real collector rejects weakened or old preparation route '+field)
check(not Path(new['future_record_path']).exists(),'no actual capture acceptance exists or was issued by source check')
record={'schema':'persistent_string_promotion_capture_v8_source_applicability_v1','author':'v11_source_resume','scope':'Narrow source applicability only: immutable writerV3, collectorV5 and postV6; frozen root-review V7 contract-selection fields remain historical. V8 is selected only by this additive record plus future independent/root applicability clearance.',
    'historical_acceptance_contract':ref(*PINS['historical_contract']),'selected_acceptance_contract':ref(*PINS['selected_contract']),'changed_contract_fields':['tool_terminal_collection_path'],
    'previous_collection_path':old['tool_terminal_collection_path'],'selected_collection_path':new['tool_terminal_collection_path'],
    'unchanged_acceptance_result_history_schema_and_fields':True,'sources':{key:ref(*PINS[key])for key in ('writer','collector','post')},'immutable_root_source_reviews':{key:ref(*PINS[key])for key in ('writer_root','collector_root','post_root')},
    'frozen_review_current_acceptance_contract_fields_are_historical_V7':True,'operational_sources_consume_external_contract_selection_field':False,
    'real_predicates_checked_with_owned_fictional_metadata':['writer.source_review','writer.validate_attestations','collector.validate_activation'],
    'future_driver_root_review_and_capsule_must_bind_applicability_record_and_independent_root_clearance':True,'checks_passed':len(checks),'checks':checks,'checked_files':checked,
    'independent_source_applicability_review_pending':True,'root_source_applicability_clearance_pending':True,'actual_acceptance_record_issued':False,'actual_capture_or_scan_or_gate_or_proof_executed':False,
    'runtime_input_map_read':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
record['checked_files'][str(Path(__file__).resolve())]=digest(Path(__file__).read_bytes())
out=H/'source-applicability.json';b=encode(record);out.open('xb').write(b)
print(json.dumps({'record':ref(out,digest(b)),'checks_passed':len(checks),'checked_files':len(record['checked_files']),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
