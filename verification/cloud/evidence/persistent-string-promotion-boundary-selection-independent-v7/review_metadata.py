"""Independent metadata-only closure reconstruction. No payload hashes, census or prepare."""
import ast,copy,datetime,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-boundary-selection-v7-draft';H=Path(__file__).parent
checked={};checks=[];read_bytes=0
def need(v,m):
 if not v:raise ValueError(m)
def ck(v,m):need(v,m);checks.append(m)
def raw(p,h=None):
 global read_bytes
 p=Path(p);need(p.suffix in ('.json','.py','.md'),'finite metadata/source file only')
 need(p.is_absolute()and p.resolve(strict=True)==p,'canonical source/metadata leaf')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20,'bounded metadata/source')
 b=p.read_bytes();a=p.lstat();need(all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'metadata identity unchanged')
 d=hashlib.sha256(b).hexdigest();need(h is None or h==d,'metadata/source digest '+str(p));checked[str(p)]=d;read_bytes+=len(b);return b
def doc(p,h=None):return json.loads(raw(p,h))
def utc(v):d=datetime.datetime.fromisoformat(v);need(d.utcoffset()==datetime.timedelta(0),'UTC');return d
source=raw(A/'assemble.py','edcc2d55b4da9f6410df5090c048c9517a3124e741c62964a4746dba52dc3616');tree=ast.parse(source)
cfg=doc(A/'source-anchors.pending.json','8cd0313bf0173d2d27bc95fe6448d4e300d2b24389b468ca0f95edde291f30b9')
binding=doc(A/'boundary-bindings.draft.json','e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683')
closure=doc(A/'finite-metadata-closure.json','b3c19514932727a5ebf8c3ffd72d1a66a9877b74b4787a56ffb8c790028988ab')
census=doc(A/'leaf-size-metadata-final.json','20a25daef3056ebffb5a06f36ec9a727238ebe315efd06666a73128af8e858b6')
reads=doc(A/'verified-metadata-reads.json','79bb5949d4d8c502e1ae50ecc3d7ce946d7c4f0dc54d23b4cbd7479252c44dd8')
summary=doc(A/'selection-summary.json','6cb6f0354d448f6699e490f1760464a4406cbc4a4324348d2d0c8fb02a6c75bd')
tool=doc(A/'selection-tool-collection.json','0d4c61362e91f56c8d5e6eaf01810a7ad6ce62be174490cbf1a9123d1aa6807b')
# Only module constants are initialized from the already source-reviewed assembler.
constants=[n for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign))]
ns={'__file__':str(A/'assemble.py')};exec(compile(ast.Module(body=constants,type_ignores=[]),'<reviewed selection constants only>','exec'),ns)
caps={'files':8192,'leaf_bytes':256*2**20,'total_bytes':2*2**30,'metadata_read_bytes':16*2**20}
ck(ns['CAPS']==summary['caps']==census['caps']==caps,'all four original limits unchanged')
ck(set(cfg)=={'schema','successor_anchors','additional_fixed_metadata'}and cfg['schema']=='persistent_string_promotion_v7_selection_source_configuration_v1','closed final configuration')
anchors=cfg['successor_anchors'];ck(set(anchors)==set(ns['SUCCESSOR_PATHS'])and all(v['path']==str(ns['SUCCESSOR_PATHS'][k])and re.fullmatch('[0-9a-f]{64}',v['sha256'])for k,v in anchors.items()),'ten concrete fixed successor anchors')
selected={};observed={};contents={};routes=[];aliases=[];extended=[];relatives=[];opaque=set();parsed=set();native=set()
def add(p,h):
 p=str(p);need(re.fullmatch('[0-9a-f]{64}',h)is not None and p.startswith('/')and str(Path(p))==p and '..'not in Path(p).parts and '.env'not in Path(p).parts,'canonical digest label')
 if p==ns['PY_ALIAS']:
  need(h==ns['PY_SHA']and selected.get(ns['PY_CANONICAL'])==h,'exact declared Python alias');aliases.append((p,h));p=ns['PY_CANONICAL']
 if (p,h)in ns['HISTORICAL']:routes.append((p,h,ns['HISTORICAL'][(p,h)]));p=ns['HISTORICAL'][(p,h)]
 need(p not in selected or selected[p]==h,'reconstruction conflicts at '+p);selected[p]=h;need(len(selected)<=8192,'reconstruction cap')
def meta(p,h):
 p=str(p);need(p in reads['files']and reads['files'][p]['sha256']==h,'reconstruction requests only recorded metadata '+p)
 need(Path(p).is_relative_to(C)or p in native,'only exact116 native receipts may be read')
 if p not in contents:
  b=raw(p,h);need(len(b)==reads['files'][p]['bytes'],'recorded metadata size');contents[p]=b
 add(p,h);observed[p]=h;return contents[p]
def md(p,h):return json.loads(meta(p,h))
base=md(ns['BASE'],ns['BASE_SHA']);ck(len(base)==17 and len(base['input_refs'])==4406,'exact4406/17 baseline')
for p,h in base['input_refs'].items():add(p,h)
for p,h in ns['FIXED'].items():add(p,h)
for ref in cfg['additional_fixed_metadata']:need(set(ref)=={'path','sha256'},'closed extra descriptor');add(ref['path'],ref['sha256'])
for ref in anchors.values():add(ref['path'],ref['sha256'])
history=md(ns['HISTORY'],ns['HISTORY_SHA'])
ck(history['jobs'][:5]==base['post_disposition_jobs']and [j['session_id']for j in history['jobs']]==[72360,87689,35992,None,46479,73700,64642],'five unchanged historical jobs plus two exact jobs')
ck(history['root_disposition']==base['auditor_bundle']['root_disposition']and len(history['all_known_control_pids'])==42,'original auditor authority and42 controls')
for job in history['jobs'][-2:]:
 for ref in job['receipt_refs']:native.add(ref['path']);add(ref['path'],ref['sha256'])
ck(len(native)==116,'only115 failed plus one archive native receipt metadata')
recipe=md(ns['RECIPE'],ns['RECIPE_SHA']);plan=md(recipe['plan']['path'],recipe['plan']['sha256']);pins=md(recipe['pins']['path'],recipe['pins']['sha256'])
ck(len(plan['modules'])==len(plan['order'])==len(pins)==694 and sum(len(v['imports'])for v in plan['modules'].values())==6675,'complete694 graph and6675 edges')
for name,row in plan['modules'].items():need(row['sha256']==pins[name],'source graph/pin agreement');add(R/row['path'],row['sha256'])
mref=anchors['materializer'];mat=meta(mref['path'],mref['sha256']);mt=ast.parse(mat)
sources=ast.literal_eval(next(n.value for n in mt.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in n.targets)))
for name,(p,h)in sources.items():add(p,h)
ck(all(list(sources[k])==[anchors[k]['path'],anchors[k]['sha256']]for k in ('plan','guard','outer','helper','source_root','source_peer','source_migration')),'final materializer constants agree with seven successor anchors')
mapkeys={'checked_files','source_inputs','source_pins','exact_input_sha256','checked_inputs','input_refs','inputs','outputs','pins','files','metadata_and_source_files_independently_hashed','metadata_and_source_files','checked_metadata_files','finite_metadata_inputs'}
copykeys={'retained_attempt_files','retained_metadata_copies'}
def sha(v):return type(v)is str and re.fullmatch('[0-9a-f]{64}',v)is not None
def mapping(m):
 for p,v in m.items():
  if type(p)is str and p.startswith('/'):
   if sha(v):add(p,v)
   elif type(v)is dict and sha(v.get('sha256')):add(p,v['sha256'])
def walk(v):
 if type(v)is list:
  for q in v:walk(q)
  return
 if type(v)is not dict:return
 for k in mapkeys:
  if type(v.get(k))is dict:mapping(v[k])
 for k in copykeys:
  if type(v.get(k))is dict:
   for original,q in v[k].items():
    if type(q)is dict and type(q.get('path'))is str and sha(q.get('sha256')):
     if type(original)is str and original.startswith('/'):add(original,q['sha256'])
     add(q['path'],q['sha256'])
 if type(v.get('path'))is str and sha(v.get('sha256')):
  p,h=v['path'],v['sha256']
  if set(v)not in ({'path','sha256'},{'path','sha256','bytes'},{'path','sha256','size'}):extended.append((p,h))
  elif p.startswith('/'):add(p,h)
  elif p.startswith('verification/cloud/'):
   absolute=str(R/p)
   if selected.get(absolute)==h:add(absolute,h)
   else:relatives.append((absolute,h))
 for k,q in v.items():
  if k not in mapkeys|copykeys:walk(q)
def expand(p,v):
 if type(v)is dict and v and all(type(q)is dict and 'kind'in q and 'path'in q for q in v.values()):opaque.add(p);return
 if type(v)is dict and v and all(type(k)is str and k.startswith('/')and sha(q)for k,q in v.items()):mapping(v);return
 walk(v)
 if type(v)is not dict:return
 if p in native and type(v.get('evidence_files'))is dict and 'command'in v and 'inputs'in v:
  for n,h in v['evidence_files'].items():need(type(n)is str and Path(n).name==n and sha(h),'receipt basename');add(Path(p).parent/n,h)
 if type(v.get('archive'))is dict and 'inventory_before_sha256'in v:
  add(Path(p).parent/'inventory-before.json',v['inventory_before_sha256']);add(Path(p).parent/'inventory-after.json',v['inventory_after_sha256'])
opaque_names={'inventory-before.json','inventory-after.json','generation-census.json','leaf-size-metadata-final.json','input-inventory.json'}
opaque.update(p for p in selected if Path(p).name in opaque_names)
while True:
 pending=sorted(p for p in selected if p not in base['input_refs']and p not in parsed and p.endswith('.json')and not Path(p).name.endswith(('stdout.json','stderr.json'))and Path(p).name not in opaque_names and (Path(p).is_relative_to(C)or p in native))
 if not pending:break
 for p in pending:parsed.add(p);expand(p,md(p,selected[p]))
ck(all(selected.get(p)==h for p,h in relatives),'all repeated relative descriptor labels close')
for p,h in extended:
 if p.startswith(('rocq/','verification/cloud/')):p=str(R/p)
 if p==ns['PY_ALIAS']and h==ns['PY_SHA']:p=ns['PY_CANONICAL']
 p=ns['HISTORICAL'].get((p,h),p)
 need(not p.startswith('/')or selected.get(p)==h,'extended descriptor omitted '+p)
checks.append('all extended absolute input descriptors close without automatic payload expansion')
ck(selected==binding['input_refs']==closure['pins']and len(selected)==7570,'every7570 selected path/digest independently reconstructed; no omissions or extra leaves')
ck(set(observed)==set(reads['files'])and len(observed)==672,'exact672 metadata/source read domain independently reconstructed')
ck(len(aliases)==len(closure['historical_lexical_alias_declarations'])==2 and len(routes)==len(closure['historical_pair_redirects'])==23,'exact two lexical alias and23 source-pair projection declarations')
ck(opaque==set(closure['opaque_archive_inventories'])and len(opaque)==14,'exact14 opaque inventory/census leaves never parsed')
ck(all(selected.get(ns['HISTORICAL'].get((p,h),p))==h for p,h in base['input_refs'].items()),'all4406 baseline inputs conserved under exact source pairs')
ck(all(selected[p]==h for p,h in ns['CURRENT'].items())and all(selected[before]==h for (p,h),before in ns['HISTORICAL'].items()),'currentPool5167/Loop9b and exact historical before sources coexist')
ck(ns['PY_ALIAS']not in selected and selected[ns['PY_CANONICAL']]==ns['PY_SHA'],'only physical canonical Python leaf selected')
ck(set(closure['origins'])==set(selected)and all(type(v)is list and v and all(type(s)is str for s in v)for v in closure['origins'].values()),'all selected labels have retained origin descriptions')
for n in ('post-disposition-history.json','root-one-shot-gate.json','preparation-result.json'):need(str(ns['OUTPUT']/n)not in selected,'future prepared output was selected')
checks.append('future bindings-v6 history/gate/result absent from selected inputs')
ck(all(binding[k]==base[k]for k in base if k not in ('recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids'))and set(binding)==set(base),'only four permitted binding fields changed')
ck(binding['post_disposition_jobs']==history['jobs']and binding['all_known_control_pids']==history['all_known_control_pids'],'actual issued seven-job/42-control history copied exactly')
ck(binding['recorded_utc']!=history['recorded_utc']and utc(binding['recorded_utc'])>=utc(history['recorded_utc'])and summary['future_prepared_history_hash_equals_issued_support_claimed']is False,'future materializer history timestamp distinct from issued support')
for name in ('source_root','source_peer','materializer_root','materializer_peer'):
 review=md(anchors[name]['path'],anchors[name]['sha256']);need(review['source_review_passed']is True and review['blocking_findings']==[] and review['proof_acceptance']is False and review['full_port_complete']is False,'final source clearance')
 need(utc(review['recorded_utc'])<=utc(binding['recorded_utc']),'final review predates binding')
 if name.endswith('_root'):need(review['issuer']=='root'and review['independent_source_review']==anchors[name.removesuffix('_root')+'_peer'],'exact root/peer source-review join')
 else:need(type(review['reviewer'])is str and review['reviewer'].strip()and review['reviewer']!='root','independent reviewer')
 for key in (('materializer',)if name.startswith('materializer')else('plan','guard','outer','helper','source_migration')):need(review['checked_files'].get(anchors[key]['path'])==anchors[key]['sha256'],'exact selected reviewed source')
 checks.append('concrete final source clearance and chronology '+name)
ck(set(census['leaves'])==set(selected)and len(census['leaves'])==7570,'all7570 stat declarations exactly match selection')
for p,row in census['leaves'].items():
 need(set(row)==set('mode uid gid dev ino nlink size mtime_ns ctime_ns'.split()),'closed recorded stat fields')
 need(all(type(v)is int and v>=0 for v in row.values())and stat.S_ISREG(row['mode'])and row['nlink']==1 and row['size']<=caps['leaf_bytes'],'recorded ordinary leaf stat declaration')
 if p in contents:need(len(contents[p])==row['size'],'independently hashed metadata matches declared stat size')
total=sum(row['size']for row in census['leaves'].values());ck(total==census['total_stat_bytes']==summary['known_input_stat_bytes']==1638318523<=caps['total_bytes'],'exact declared total bytes within2GiB; no fresh payload census')
bref={'path':str(A/'boundary-bindings.draft.json'),'sha256':checked[str(A/'boundary-bindings.draft.json')],'bytes':1524625}
ck(census['binding']==summary['binding']==bref and census['explicit_closure_before_stat']['sha256']==checked[str(A/'finite-metadata-closure.json')],'binding/closure/stat record anchors agree')
ck(summary['pending_successor_anchors']==[]and summary['extended_descriptors_without_selected_leaf_count']==0 and summary['post_disposition_jobs']==7 and summary['historical_leaders']==467 and summary['historical_controls']==42,'complete final summary scope')
start=tool['start'];terminal=tool['terminal'];ck(start['tool']=='exec_command'and terminal['tool']=='write_stdin'and start['tool_result']['chunk_id']=='ff75ec'and start['tool_result']['session_id']==terminal['arguments']['session_id']==38903 and terminal['tool_result']['chunk_id']=='b2a5bb'and terminal['tool_result']['exit_code']==0,'complete actual metadata assembly start/terminal')
ck(start['arguments']['cmd']=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -I -B '+str(A.relative_to(R)/'assemble.py')+' --finalize'and start['arguments']['workdir']==str(R),'exact retained metadata assembly command')
ck(start['tool_result']['output']==''and terminal['tool_result']['output']==json.dumps(summary,indent=2,sort_keys=True)+'\n'and tool['source_sha256']==checked[str(A/'assemble.py')]and tool['configuration_sha256']==checked[str(A/'source-anchors.pending.json')],'actual stdout exactly final summary and frozen source/config')
for d in (binding,closure,census,reads,summary,tool):need(d['proof_acceptance']is False and d['full_port_complete']is False,'no proof/full acceptance')
ck(summary['selected_payload_contents_read']is False and summary['current_694_physical_payloads_hashed']is False and summary['actual_prepare_executed']is False and census['current_payload_hashes_verified']is False,'honest declaration-only payload/stat scope')
raw(Path(__file__))
details={'schema':'persistent_string_promotion_boundary_selection_independent_metadata_details_v7','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'metadata_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'checked_files':checked,'binding':{k:bref[k]for k in ('path','sha256')},'input_count':7570,'total_stat_bytes':total,'baseline_inputs_conserved':4406,'independently_reconstructed_read_domain':672,'input_closure_reconstructed_without_author_build':True,'new_receipt_metadata_count':116,'jobs':7,'leaders':467,'controls':42,'fresh_stat_census_performed':False,'selected_payload_contents_hashed':False,'actual_prepare_executed':False,'current_absence_observed':False,'proof_acceptance':False,'full_port_complete':False,'scope':'Independent reachable path/hash-label reconstruction from exact672 pinned metadata/source documents, complete retained stat-declaration verification and final source review bindings. No selected proof/archive/binary payload hashes, fresh payload stat census, process scan or prepare execution. Prior working review historical checked maps were not replayed as current physical inputs.'}
p=H/'review-details.json';b=(json.dumps(details,indent=2,sort_keys=True)+'\n').encode();p.open('xb').write(b)
print(json.dumps({'details':str(p),'sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'metadata_source_files_hashed':len(checked),'inputs':7570,'stat_bytes':total,'actual_prepare_executed':False,'full_port_complete':False},sort_keys=True))
