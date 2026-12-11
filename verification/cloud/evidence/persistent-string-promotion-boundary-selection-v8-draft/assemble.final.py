"""Additive selection after capture39652 refusal; metadata reads and leaf stat only.

No payload contents, process scan, preparation, production main, proof or gate.
Every publication is exclusive. A held historical review is never new authority.
"""
import copy,datetime,hashlib,json,re,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
BASE=E/'persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json'
BASE_SHA='e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683'
OLD_HISTORY=BASE.parent/'history-selection.json'
OLD_HISTORY_SHA='5accba5115bb6312887c6cb6abee330909a296904d0561561f63b3c2f24abf8a'
RESTORED=E/'persistent-string-promotion-boundary-selection-root-review-v6/review.py'
RESTORED_SHA='f339b4b5da80409383360928742a783b7c1c5010b04aa20a9f7f93c6cbfc2f9d'
HELD_SHA='580877dc857fad4731279903a903574911ef9464bcba49438c838f5859960ad5'
HELD=E/'persistent-string-promotion-capture-v7-census-refusal-v1/root-selection-review-colliding-source.py'
ROOTS={
 'failure':(C/'persistent-string-promotion-boundary-preparation-v7-census-failure-root-disposition-v1.json','153e53053a671d7a7951114246d860364f7560177a40a391d0b34a2219335b10'),
 'held_selection':(C/'persistent-string-promotion-boundary-selection-root-draft-review-v6.json','e0de38303eef9f7a96276b7aac8c0812f2a43172f0e46cd99581b1c60d20b39f'),
 'capture_source':(C/'persistent-string-promotion-boundary-preparation-root-source-review-v6.json','078775d952fa071632fe6af1dcac14b8f7bccc16eb4df89eb7c48c607f8d6376'),
}
REQUIRED_DIRECT={
 E/'persistent-string-promotion-boundary-preparation-root-launch-v7':{'start.json','poll-001.json','tool-terminal-collection.json','command-request.json','issue-request.py','issue-source-derivation.json','issue-tool-return.json','command-read-tool-return.json','resource-observation.json'},
 E/'persistent-string-promotion-boundary-preparation-v7':{'declared-input-refs.json','checked-input-refs.json','metadata-capture.json','outcome.json','source-arguments.json'},
 E/'persistent-string-promotion-capture-v7-census-refusal-v1':{'restoration.json','restoration-tool-return.json','root-selection-review-colliding-source.py','review-failure.py','failure-review-tool-return.json'},
}
MAX_FILES=8192;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30;MAX_METADATA=16*2**20
IDENTITY=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
def need(value,message):
 if not value:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
def descriptor(p,h):
 need(type(p)is str and p.startswith('/')and str(Path(p))==p and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'full SHA256')
 return {'path':p,'sha256':h}
def identity(s):return {k:getattr(s,'st_'+k)for k in IDENTITY}
def project(p,h):
 descriptor(p,h)
 return str(HELD)if(p,h)==(str(RESTORED),HELD_SHA)else p
def merge(base,declared):
 result=dict(base);redirects=[]
 for label,items in declared:
  need(type(items)is dict,'exact declared map')
  for p,h in items.items():
   q=project(p,h)
   if q!=p:redirects.append({'from':p,'to':q,'sha256':h,'declared_by':label})
   need(q not in result or result[q]==h,'conflicting physical input '+q)
   result[q]=h
 need(len(result)<=MAX_FILES,'8192 file cap')
 need(all(result.get(p)==h for p,h in base.items()),'every original physical pin preserved')
 return result,redirects
def validate_failure(value):
 need(value['schema']=='persistent_string_promotion_capture_v7_census_failure_root_disposition_v1'and value['issuer']=='root','root failure disposition')
 need(value['tool_session']==39652 and type(value['tool_session'])is int and type(value['tool_terminal_exit_code'])is int and value['tool_terminal_exit_code']==1,'exact failed actual session')
 need(type(value['payload_read_count'])is int and value['payload_read_count']==0,'zero selected payload reads')
 for key in ('actual_full_preparation_accepted','actual_prepare_called','ordinary_proof_or_audit_job_created','proof_sources_modified','selected_payload_hashes_reverified','current_process_absence_observed','proof_acceptance','full_port_complete','gate_issued','compiler_launch_authorized'):
  need(value[key]is False,'failure may not widen authority '+key)
 need(value['superseded_review_not_authority_for_new_admission']is True,'held root review explicitly superseded')
 need(value['superseded_selection_root_review']==descriptor(str(ROOTS['held_selection'][0]),ROOTS['held_selection'][1]),'exact held review')
 need(value['canonical_historical_helper_restored']==descriptor(str(RESTORED),RESTORED_SHA),'exact restored historical source')
 need(value['collision_source']=={'path':str(HELD),'sha256':HELD_SHA,'bytes':8828},'exact retained collision')
class Metadata:
 def __init__(self):self.checked={}
 def read(self,path,expected):
  p=Path(path);descriptor(str(p),expected)
  need(p.is_relative_to(C)or(p.is_relative_to(Path('/workspace/.proof-native'))and p.suffix=='.json'),'bounded metadata/source domain')
  need(p.suffix in ('.json','.py','.md','.txt','.diff'),'metadata/source suffix')
  before=p.lstat();need(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=MAX_METADATA and p.resolve()==p,'bounded single-link canonical metadata')
  raw=p.read_bytes();need(identity(before)==identity(p.lstat())and sha(raw)==expected,'metadata identity/hash '+str(p))
  if str(p)in self.checked:need(self.checked[str(p)]=={'sha256':expected,'bytes':len(raw)},'stable metadata repeated read')
  self.checked[str(p)]={'sha256':expected,'bytes':len(raw)}
  return raw
 def doc(self,path,expected):return json.loads(self.read(path,expected))
def census(pins):
 rows={};total=0
 for name,h in sorted(pins.items()):
  descriptor(name,h);p=Path(name)
  need(p.is_relative_to(R)or p.is_relative_to(Path('/workspace/.proof-native'))or p.is_relative_to(Path('/workspace/.proof-linux'))or name=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','physical input domain')
  s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<=s.st_size<=MAX_LEAF,'physical stat-only canonical leaf')
  for parent in p.parents:need(stat.S_ISDIR(parent.lstat().st_mode)and parent.resolve()==parent,'physical canonical ancestor')
  rows[name]=identity(s);total+=s.st_size;need(total<=MAX_TOTAL,'2GiB total stat-only cap')
 return rows,total
def save(name,value):
 raw=encode(value);need(len(raw)<=MAX_METADATA,'bounded generated metadata output')
 path=D/name
 with path.open('xb')as out:out.write(raw)
 return {'path':str(path),'sha256':sha(raw),'bytes':len(raw)}
def build(config):
 need(set(config)=={'schema','direct_metadata','failure_accountability','accountability_packet'}and config['schema']=='persistent_string_promotion_selection_v8_configuration_v1','closed concrete configuration')
 m=Metadata();base=m.doc(BASE,BASE_SHA);hist=m.doc(OLD_HISTORY,OLD_HISTORY_SHA)
 need(len(base)==17 and len(base['input_refs'])==7570 and len(base['post_disposition_jobs'])==7,'exact original binding')
 need(base['input_refs'][str(RESTORED)]==RESTORED_SHA,'unchanged original restored pin')
 need(len(base['all_known_control_pids'])==42 and hist['leader_count']==467 and hist['control_pids']==base['all_known_control_pids'],'exact ordinary history census')
 need(hist['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689] and hist['null_session_retained']is True,'six positive sessions and genuine null job')
 need([j['session_id']for j in base['post_disposition_jobs']]==[72360,87689,35992,None,46479,73700,64642],'ordinary job chronology unchanged')
 roots={k:m.doc(p,h)for k,(p,h)in ROOTS.items()};validate_failure(roots['failure'])
 need(roots['held_selection']['binding']==descriptor(str(BASE),BASE_SHA),'held review original binding only')
 need(roots['capture_source']['source_review_passed']is True and roots['capture_source']['blocking_findings']==[],'historical failed capture source reviewed')
 peer_ref=config['failure_accountability'];need(type(peer_ref)is dict and set(peer_ref)=={'path','sha256'},'concrete independent failure descriptor')
 peer=m.doc(peer_ref['path'],peer_ref['sha256'])
 need(peer['blocking_findings']==[] and peer['proof_acceptance']is False and peer['full_port_complete']is False,'failure peer scope')
 need(peer['schema']=='persistent_string_promotion_capture_v7_census_failure_independent_review_v1'and peer['failure_accountability_review_passed']is True,'exact independent failure review passed')
 need(peer['root_disposition']==descriptor(str(ROOTS['failure'][0]),ROOTS['failure'][1]),'peer binds exact root failure')
 need(peer['restored_source']==descriptor(str(RESTORED),RESTORED_SHA)and peer['preserved_colliding_source']=={'path':str(HELD),'sha256':HELD_SHA,'bytes':8828},'peer binds exact restored and held source')
 for key in ('execution_authorization','compiler_launch_authorized','actual_full_preparation_accepted','actual_prepare_called','current_process_absence_observed','proof_acceptance','full_port_complete','gate_issued','selected_payload_hashes_reverified'):
  need(peer[key]is False,'independent accountability is not runtime authority '+key)
 need(peer.get('reviewer')not in (None,'','root'),'independent reviewer identity')
 declared=[(str(p),roots[k]['checked_files'])for k,(p,h)in ROOTS.items()]
 declared.append((peer_ref['path'],peer['checked_files']))
 extras={str(BASE):BASE_SHA,str(OLD_HISTORY):OLD_HISTORY_SHA,**{str(p):h for p,h in ROOTS.values()},peer_ref['path']:peer_ref['sha256']}
 required={str(directory/name)for directory,names in REQUIRED_DIRECT.items()for name in names}
 direct=config['direct_metadata'];need(type(direct)is list and {v['path']for v in direct}==required and len(direct)==len(required),'all19 actual failure/restoration controls')
 for value in direct+config['accountability_packet']:
  need(type(value)is dict and set(value)=={'path','sha256'},'finite metadata descriptor')
  p,h=value['path'],value['sha256'];m.read(p,h);need(p not in extras or extras[p]==h,'same explicit metadata pin');extras[p]=h
 declared.append(('explicit actual control metadata',extras))
 pins,redirects=merge(base['input_refs'],declared)
 for label,items in declared:
  for p,h in items.items():m.read(project(p,h),h)
 need(pins[str(RESTORED)]==RESTORED_SHA and pins[str(HELD)]==HELD_SHA,'restored and retained physical sources coexist')
 need(m.checked[str(RESTORED)]['bytes']==6075 and m.checked[str(HELD)]['bytes']==8828,'exact restored and retained source sizes')
 need({(r['from'],r['to'],r['sha256'])for r in redirects}=={(str(RESTORED),str(HELD),HELD_SHA)},'only exact one historical pair projection')
 for name in ('preparation-result.json','post-disposition-history.json','root-one-shot-gate.json'):
  need(str(E/'persistent-string-promotion-boundary-bindings-v6'/name)not in pins,'future prepared output not selected')
 addition={p:h for p,h in pins.items()if p not in base['input_refs']}
 need(all(p in m.checked and m.checked[p]['sha256']==h for p,h in addition.items()),'every new leaf is bounded metadata/source actually checked')
 rows,total=census(pins)
 need(sum(rows[p]['size']for p in base['input_refs'])==1638318523,'unchanged original stat census after restoration')
 stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
 for record in (base,roots['failure'],peer):
  need(datetime.datetime.fromisoformat(record['recorded_utc'])<=datetime.datetime.fromisoformat(stamp),'binding follows actual failure/accountability')
 successor=copy.deepcopy(base);successor['recorded_utc']=stamp;successor['input_refs']=dict(sorted(pins.items()))
 need(all(same(successor[k],base[k])for k in base if k not in ('recorded_utc','input_refs')),'only timestamp and additive physical map may change')
 for k in ('proof_acceptance','full_port_complete'):need(successor[k]is False,'no proof authority')
 # New companion retains exact historical vectors; it points to the newly
 # emitted binding and records that new bounded metadata read.
 bref=save('boundary-bindings.draft.json',successor);m.read(bref['path'],bref['sha256'])
 companion=copy.deepcopy(hist);companion['binding']={k:bref[k]for k in ('path','sha256')}
 companion['checked_metadata_files'][bref['path']]=bref['sha256']
 href=save('history-selection.json',companion)
 lref=save('leaf-size-metadata-final.json',{'schema':'persistent_string_promotion_selection_v8_stat_only_census_v1','input_count':len(pins),'total_input_bytes_stat_only':total,'base_input_count':7570,'base_stat_bytes':1638318523,'rows':rows,'payload_contents_read':False,'current_process_absence_observed':False,'proof_acceptance':False,'full_port_complete':False})
 readref=save('metadata-read-ledger.json',{'schema':'persistent_string_promotion_selection_v8_metadata_read_ledger_v1','checked_metadata_files':m.checked,'metadata_leaf_limit_bytes':MAX_METADATA,'selected_payload_hashes_reverified':False,'proof_acceptance':False,'full_port_complete':False})
 closure=save('incremental-closure.json',{'schema':'persistent_string_promotion_selection_v8_incremental_closure_v1','base_binding':descriptor(str(BASE),BASE_SHA),'binding':{k:bref[k]for k in ('path','sha256')},'history_selection':{k:href[k]for k in ('path','sha256')},'checked_map_roots':{k:descriptor(str(p),h)for k,(p,h)in ROOTS.items()},'failure_accountability':peer_ref,'direct_metadata':direct,'accountability_packet':config['accountability_packet'],'added_input_refs':dict(sorted(addition.items())),'historical_pair_projections':redirects,'root_review_e0de_is_superseded_for_new_admission':True,'closure_scope':'Exact explicit checked-map union and full finite actual failure/restoration controls; inherited7570 physical map unchanged. Historical nested declarations remain metadata, not recursively expanded payload inventories.','all_original7570_pins_preserved_exactly':True,'input_count':len(pins),'added_count':len(addition),'total_input_bytes_stat_only':total,'added_stat_bytes':sum(rows[p]['size']for p in addition),'post_disposition_jobs_unchanged':True,'ordinary_jobs':7,'leaders':467,'controls':42,'prepared_output_history_will_use_new_binding_timestamp':True,'restored_original_observed':{'path':str(RESTORED),'sha256':RESTORED_SHA,'bytes':m.checked[str(RESTORED)]['bytes'],'stat':rows[str(RESTORED)]},'stat_census':lref,'metadata_reads':readref,'actual_prepare_executed':False,'selected_payload_contents_read':False,'current_process_absence_observed':False,'physical_validator_modified':False,'proof_acceptance':False,'full_port_complete':False})
 return {'binding':bref,'history_selection':href,'incremental_closure':closure,'input_count':len(pins),'added_count':len(addition),'total_input_bytes_stat_only':total,'ordinary_jobs':7,'leaders':467,'controls':42,'metadata_reads':len(m.checked),'proof_acceptance':False,'full_port_complete':False}
def main():
 need(len(sys.argv)==3 and sys.argv[1]=='--config','exact --config argument')
 path=Path(sys.argv[2]);need(path.parent==D and path.name=='configuration.final.json','fixed final configuration')
 size=path.lstat().st_size;need(size<=MAX_METADATA,'bounded configuration before read');raw=path.read_bytes();need(len(raw)==size,'stable configuration size')
 print(json.dumps(build(json.loads(raw)),sort_keys=True))
if __name__=='__main__':main()
