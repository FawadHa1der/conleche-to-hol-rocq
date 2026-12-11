"""Independent finite source-packet and held finalizer review; no finalizer execution."""
import ast,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13';M=E/'persistent-string-promotion-boundary-builder-source-v8';HERE=Path(__file__).parent
GENERATED={Path('/workspace/.proof-native/linux-generated')/n for n in ('AguaCheckerSourceData.v','AguaCheckerSourcePart040.v','AguaCheckerSourcePart041.v')};checked={};checks=[]
def raw(p,want=None):
 p=Path(p);assert (p.is_relative_to(R)or p in GENERATED)and p.suffix in ('.py','.json','.md','.txt','.v');b=p.lstat();assert p.resolve(strict=True)==p and stat.S_ISREG(b.st_mode)and b.st_nlink==1 and b.st_size<=16*2**20
 value=p.read_bytes();a=p.lstat();assert all(getattr(b,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 h=hashlib.sha256(value).hexdigest();assert want is None or h==want,(str(p),want,h);assert str(p)not in checked or checked[str(p)]==h;checked[str(p)]=h;return value
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def check(label,condition):assert condition,label;checks.append(label)
def descriptor(r):raw(r['path'],r['sha256']);return r
def definitions(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def source_node(t):
 values=[n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES'];assert len(values)==1;return values[0]
manifest=doc(H/'manifest.json','8e046df926f9bad2cb0a47daee06392824625ac37a510417c16d1f14d591f289');freeze=doc(H/'freeze.json','ace9eabe095b8e88112b8b04ed9bfea1033552f2338b3ea7cfc738f3ae53f5d6')
check('exact197 frozen author source/metadata entries',manifest['file_count']==len(manifest['files'])==197 and freeze['manifest']==ref(H/'manifest.json')and freeze['file_count']==197)
total=0
for p,h in manifest['files'].items():total+=len(raw(p,h))
check('exact17803743 author source metadata bytes',total==manifest['source_metadata_bytes']==17803743)
tool=doc(H/'freeze-tool-return.json');terminal=tool['tool_result'];value=json.loads(terminal['output'])
check('retained exact author freeze return matches all outputs',terminal['chunk_id']=='a947d0'and terminal['exit_code']==0 and value['manifest']==ref(H/'manifest.json')and value['freeze']==ref(H/'freeze.json')and value['file_count']==197 and value['source_metadata_bytes']==total)
check('author source records grant no execution or proof authority',all(r[k]is False for r in (manifest,freeze)for k in ('execution_authorization','proof_acceptance','full_port_complete')))
context=doc(M/'materializer-context.json','1404cf297bc9683466d6273282475c39a5ba98f04adb1b852cdcfe3244fd5ca7')
check('exact seven MAT/context descriptors bound by combined freeze',set(context)=={'materializer_draft','materializer_finalizer','materializer_manifest','materializer_freeze','prepared_context_source','prepared_context_root','prepared_context_peer'}and context==manifest['materializer_context'])
for r in context.values():descriptor(r)
mm=doc(context['materializer_manifest']['path']);mf=doc(context['materializer_freeze']['path'])
mtotal=sum(len(raw(p,h))for p,h in mm['files'].items())
check('exact41 MAT author entries and5701258 bytes',len(mm['files'])==mm['file_count']==mf['file_count']==41 and mtotal==mm['source_metadata_bytes']==mf['source_metadata_bytes']==5701258)
check('MAT freeze binds exact manifest and draft/finalizer',mf['manifest']==context['materializer_manifest']and mf['materializer_draft']==context['materializer_draft']and mf['materializer_finalizer']==context['materializer_finalizer'])

# Independently derive the finalizer from the frozen predecessor; no exec/import.
final=raw(M/'finalize-source.py','b1f2a3ca5e0cac7dedef0e9f03599724926a019ecb82149fba8f9a9264801093').decode()
old=raw(E/'persistent-string-promotion-boundary-builder-source-v7/finalize-source.py','4615d5ff8877628c2206c2348156c6d5165b0bba9cf052f7a780e3d11864adfa').decode()
changes={"DRAFT=H/'materialize_boundary.draft.py'":"DRAFT=H/'materialize_boundary.draft02.py'",'86f3205b69b20acaf9192bd951cdb3feacf04a1242c12dd1602597176daa04f7':'d669d66b941f382a4a1c915b7e4c42ea4bbbabec5d51121fa3b25e31db514eae','persistent_string_promotion_recovery_root_source_review_v12':'persistent_string_promotion_recovery_root_source_review_v13','persistent_string_promotion_recovery_independent_source_review_v12':'persistent_string_promotion_recovery_independent_source_review_v13','promotion_boundary_materializer_v7_two_review_pin_finalization_v1':'promotion_boundary_materializer_v8_two_review_pin_finalization_v1'}
expected=old
for a,b in changes.items():check('one exact finalizer literal '+a,expected.count(a)==1);expected=expected.replace(a,b)
check('only five finalizer literals changed byte exactly',expected==final)
check('author derivation agrees with independent fixed replacements',doc(M/'finalizer-derivation.json')['exact_literal_changes']==changes)
fd=definitions(final);check('other finalizer definitions conserved',all(fd[k]==v for k,v in definitions(old).items()if k!='finalize'))
fn=fd['finalize']
obligations=["all(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)for h in (root_sha,peer_sha))","[k for k,v in sources.items()if v[1]is None]==['source_root','source_peer']","root['schema']=='persistent_string_promotion_recovery_root_source_review_v13' and root['issuer']=='root'","peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v13' and peer['reviewer']!='root' and type(peer['reviewer'])is str and peer['reviewer'].strip()","root['independent_source_review']=={'path':peer_path,'sha256':peer_sha}","record['source_review_passed']is True and record['blocking_findings']==[]","all(record[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))","record['checked_files'].get(str(DRAFT))==DRAFT_SHA","for key in ('plan','guard','outer','helper','source_migration'):","p,h=sources[key];assert record['checked_files'].get(p)==h;raw(p,h)","{k for k in sources if sources[k]!=old_sources[k]}=={'source_root','source_peer'}","assert ast.dump(old)==ast.dump(new),'only two SOURCES pins may change'"]
for token in obligations:check('finalizer conserves predicate '+token,fn.count(token)==1)
check('finalizer accepts exactly two CLI SHA arguments',"assert len(sys.argv)==3"in final and 'def finalize(root_sha,peer_sha):'in final)
check('finalizer no prepare materialize import/exec calls',not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ('prepare','materialize','exec','eval','__import__')for n in ast.walk(ast.parse(final))))
check('both finalizer outputs exclusive create',"with p.open('x')as f:f.write(result)"in fn and "with(H/'source-finalization.json').open('x')"in fn)
check('finalizer returned record cannot grant runtime authority',all(repr(k)+':False'in fn for k in ('actual_prepare_performed','actual_gate_issued','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
draft=raw(context['materializer_draft']['path'],context['materializer_draft']['sha256']).decode();tree=ast.parse(draft);node=source_node(tree);sources=ast.literal_eval(node.value);target=ast.get_source_segment(draft,node)
fictional=dict(sources);fictional['source_root']=(sources['source_root'][0],'1'*64);fictional['source_peer']=(sources['source_peer'][0],'2'*64);replacement='SOURCES = '+repr(fictional)
check('exact unique SOURCES assignment replacement site',draft.count(target)==1)
changed=draft.replace(target,replacement,1);changed_tree=ast.parse(changed);tree.body.remove(node);changed_tree.body.remove(source_node(changed_tree))
check('fictional substitution keeps all other source bytes',draft.split(target)==changed.split(replacement)and definitions(draft)==definitions(changed)and ast.dump(tree)==ast.dump(changed_tree))
check('fictional substitution changes only two hashes no paths',{k for k in sources if sources[k]!=fictional[k]}=={'source_root','source_peer'}and all(sources[k][0]==fictional[k][0]for k in sources))

# Component reviews are source evidence, not executable or runtime admission.
component_refs={
 'combined_reconstruction':{'path':str(HERE/'combined-reconstruction.json'),'sha256':'0089021d2b4b8d7705f0911907d0b4d96706df1b34b9a383b403474d4171630c'},
 'materializer_source_checks':{'path':str(HERE/'materializer-source-checks.json'),'sha256':'1f93de06b8b98c149446d36e4d32a4c830efa58fa705e3acb13bc97ceefe6178'},
 'guard_outer_peer':{'path':str(HERE/'guard-outer-peer-v1/review.json'),'sha256':'8403e52373066753e295ccf170896f1071f164f54d202bd7ac903b24073f5c93'},
 'helper_peer':manifest['component_reviews']['helper_peer'],
 'provider_peer':manifest['component_reviews']['provider_peer'],
 'routes_peer':{'path':str(H/'routes-independent-draft03-v1/review.json'),'sha256':'660123da2d90d848424384a2a05ed63c7ce0e9fc5db395d5d65b881573cbc62b'},
 'migration_peer':{'path':str(H/'migration-independent-draft02-v1/review.json'),'sha256':'7eaf51b730833a45b38db078aaf2e5159097d141131e07a230be2c1ef441f49f'}}
components={}
for name,r in component_refs.items():
 value=doc(r['path'],r['sha256']);components[name]=value
 for p,h in value['checked_files'].items():raw(p,h)
 check('component '+name+' cannot grant execution/proof/completion',all(value[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
check('concrete reconstruction and MAT41 checks passed',components['combined_reconstruction']['concrete_reconstruction_passed']is True and components['combined_reconstruction']['checks_passed']==39 and components['materializer_source_checks']['source_reconstruction_passed']is True and components['materializer_source_checks']['checks_passed']==41)
check('independent guard/outer and helper components passed without blockers',components['guard_outer_peer']['blocking_findings']==[] and components['guard_outer_peer']['check_count']==1167 and components['helper_peer']['source_review_passed']is True and components['helper_peer']['blocking_findings']==[])
check('provider implementation component passed separately',components['provider_peer']['source_review_passed']is True and components['provider_peer']['provider_component_source_clearance']is True and components['provider_peer']['actual_final_physical_feasibility_established']is False)
check('route and migration supporting components passed without source blockers',components['routes_peer']['component_source_correspondence_passed']is True and components['routes_peer']['source_blocking_findings']==[] and components['migration_peer']['component_source_review_passed']is True and components['migration_peer']['blocking_findings']==[])
check('selected route baseline and migration exact source identities',components['routes_peer']['source']['sha256']=='101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6'and components['migration_peer']['source']['sha256']==manifest['outputs']['migration']['sha256'])
plan=doc(manifest['outputs']['plan']['path']);check('all892 source declarations equal author manifest declarations',len(plan['source_inputs'])==892 and manifest['declared_physical_source_inputs']==plan['source_inputs'])
for p,h in plan['source_inputs'].items():check('source declaration included in final physical hash census '+p,checked.get(p)==h)
guard=raw(manifest['outputs']['guard']['path']).decode();helpers=ast.literal_eval(next(n.value for n in ast.parse(guard).body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='HELPERS'))
for name,h in helpers.items():raw(C/(name+'.py'),h)
check('exact interpreter-generated source boundary only',{Path(p)for p in checked if not Path(p).is_relative_to(R)}==GENERATED)
for name in ('reconstruction-tool-collection.json','materializer-check-v1-error-tool-return.json','materializer-check-v2-tool-return.json','check-materializer.py','check-materializer-v2.py'):
 raw(HERE/name)
raw(Path(__file__))
result={'schema':'promotion_v13_frozen_source_packet_independent_checks_v1','checks_passed':len(checks),'checks':checks,'checked_files':checked,'component_reviews':component_refs,'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),'exact_author_freeze_tool_return':ref(H/'freeze-tool-return.json'),'materializer_context':context,'finalizer_source_review_passed':True,'finalizer_executed':False,'all_frozen_packet_pins_match':True,'declared_physical_source_inputs_rehashed':892,'supporting_route_count_blocker_is_historical_unrepresented_census':True,'runtime_representation_feasibility_established':False,'blocking_findings':[],'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=HERE/'frozen-packet-checks.json'
with out.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'report':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'checks_passed':len(checks),'checked_files':len(checked),'finalizer_executed':False,'full_port_complete':False}))
