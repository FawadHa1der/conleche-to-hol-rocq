"""Finite source/retained-metadata supplement; no tool, artifact or process reads."""
import hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';L=R/'verification/logs'
O=C/'evidence/hol-dynamic-stage2-linux-source-design-v1';READS={}
def check(x,m):
 if not x:raise ValueError(m)
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,expected=None):
 check(p.is_relative_to(R) and p.resolve()==p and p.suffix in ('.json','.py','.ml','.md'),'finite repository source path')
 s=p.stat();identity=[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
 check(stat.S_ISREG(s.st_mode) and s.st_nlink==1,'regular source input')
 b=p.read_bytes();t=p.stat();check(identity==[t.st_dev,t.st_ino,t.st_mode,t.st_nlink,t.st_size,t.st_mtime_ns,t.st_ctime_ns],'identity changed')
 row={'sha256':digest(b),'bytes':len(b),'identity':identity}
 check(expected is None or row['sha256']==expected,'pin mismatch '+str(p))
 check(str(p)not in READS or READS[str(p)]==row,'source mutation')
 READS[str(p)]=row;return b
def obj(p,expected=None):return json.loads(read(p,expected))
def emit(name,data):
 with (O/name).open('x')as f:json.dump(data,f,indent=2,sort_keys=True);f.write('\n')
def main():
 read(Path(__file__).resolve())
 pins=obj(O/'input-pins.json')
 for p,row in pins.items():read(Path(p),row['sha256'])
 inv=obj(O/'inventory.json','2d702c62a256542c92e2f44ba98e1a659f4a8d7886579a234dd45f3a77f32b01')
 audit=obj(O/'exact-audit-contract.json')
 reconstruction=obj(C/'hol-project-reconstruction-manifest-v1.json')
 proof=obj(L/'hol-native-dynamic-restore-stage2-proof-proposal-v4.json')
 build=obj(L/'hol-native-dynamic-restore-stage2-build-proposal-v8.json')
 hundredplan=obj(C/'remaining100-linux-plan-v3.json')
 hundred_sources={}
 for n in ('remaining100_prestate.ml','remaining100_exports.ml','remaining100_ledger.ml'):
  p=C/n;b=read(p,hundredplan['source_and_helper_pins'][str(p)]);hundred_sources[n]={'sha256':digest(b),'bytes':len(b)}
 sources=inv['all373_source_facts'];names=set(sources)
 projectrows={r['unit']:r for r in reconstruction['sources']}
 targetrows={r['unit']:r for r in inv['stage2_dependency_records']}
 local=[];graph={};providers={};ordering=inv['project_source_baseline']+[r['unit']for r in inv['loads']if r['role']=='mathematical_source']
 rank={n:k for k,n in enumerate(ordering)}
 for n,row in sources.items():
  lexical=set(row['source_open_order'])|set(row['qualified_module_references'])
  if 'Checker'in lexical:
   check(n in ('Eq_install','Nat_install','Quot_install','Zero_install'),'unexpected Checker qualification')
   content=read(R/row['source'],row['sha256']).decode()
   marker='module Make (Checker : sig val facts : (string * thm) list end) = struct'
   check(marker in content and 'let fact s = List.assoc s Checker.facts;;'in content,'local functor binding')
   check('Checker'not in (projectrows[n]['historical_runtime_descriptor']or{}).get('required_initializers',[]),'unexpected runtime Checker global')
   local.append({'unit':n,'source':row['source'],'line':content[:content.index(marker)].count('\n')+1,'exact_local_binder':marker,'qualified_use':'Checker.facts','classification':'local functor parameter; not external compiled global'})
   lexical.remove('Checker')
  historical=set((projectrows[n]['historical_runtime_descriptor']or{}).get('required_initializers',[]))
  stage2=set(targetrows[n]['project_dependencies'])|set(targetrows[n]['external_provider_names'])if n in targetrows else set()
  deps=lexical|historical|stage2
  graph[n]={'source_lexical_project_dependencies':sorted(lexical&names),'historical_initializer_project_dependencies':sorted(historical&names),'stage2_corrected_namespace_project_dependencies':sorted(stage2&names),'union_project_dependencies':sorted(deps&names),'external_name_candidates':sorted(deps-names),'historical_descriptor_catalog':(projectrows[n]['historical_runtime_descriptor']or{}).get('catalog'),'current_compiled_dependencies_observed':False}
  check(all(rank[d]<rank[n]for d in deps&names),'project source relation not topological '+n)
 targets=[r['unit']for r in inv['loads']if r['role']=='mathematical_source']
 closure=set(targets);todo=list(targets)
 while todo:
  n=todo.pop()
  for d in graph[n]['union_project_dependencies']:
   if d not in closure:closure.add(d);todo.append(d)
 ext=sorted({d for n in closure for d in graph[n]['external_name_candidates']})
 for n in ext:
  provider={'List':'Stdlib__List','Printf':'Stdlib__Printf','Sys':'Stdlib__Sys'}.get(n,n)
  check(provider in reconstruction['toolchain_and_core_units'],'unclassified external candidate '+n)
  providers[n]={'historical_module_provider':provider,'source_relation':'unqualified standard-library alias'if n!=provider else 'historical provider unit name','current_Linux_CMI_CMO_CRC_or_shared_library_authentication':None}
 # Check actual source arrays, literal quotation payloads, and auditor qualification order.
 arrays=[];flat=[]
 records={x['unit']:x for x in build['source_cohort']['records']}
 for n in targets:
  r=records[n];arr=r['export_array'];source=read(R/sources[n]['source'],sources[n]['sha256']).decode()
  pattern=r'let\s+'+re.escape(arr['array'])+r'\s*=\s*\[(.*?)\]\s*;;'
  match=re.search(pattern,source,re.S);check(match is not None,'source export array '+n)
  pairs=re.findall(r'"([A-Za-z_0-9]+)"\s*,\s*([A-Za-z_0-9]+)',match.group(1))
  check([a for a,b in pairs]==arr['named_exports']and all(a==b for a,b in pairs),'exact name/value export ownership '+n)
  arrays.append({'unit':n,'array':arr['array'],'ordered_names':[a for a,b in pairs],'source_array_line':source[:match.start()].count('\n')+1,'textual_name_value_identity':True})
  flat.extend(n+'.'+a for a,b in pairs)
 check(flat==proof['expected_exports']==[r['name']for r in audit['exact_export_quotations']],'146 ordered exports')
 audsrc=read(L/'hol-native-dynamic-restore-stage2-export-audit-v1.ml').decode()
 expected_body=audsrc.split('let expected_exports = [',1)[1].split('let actual_exports =',1)[0]
 quoted=re.findall(r'\("([^"]+)",\s*("(?:\\.|[^"\\])*")\)',expected_body)
 check([(n,json.loads(q))for n,q in quoted]==[(r['name'],r['quotation'])for r in audit['exact_export_quotations']],'146 exact auditor quotation strings')
 actual_body=audsrc.split('let actual_exports = List.concat [',1)[1].split('let declaration_expected =',1)[0]
 refs=re.findall(r'List\.map \(fun \(n,th\) -> "([A-Za-z_0-9]+)\." \^ n,th\) ([A-Za-z_0-9]+)\.([A-Za-z_0-9]+)',actual_body)
 check(refs==[(r['unit'],r['unit'],r['array'])for r in arrays],'31 auditor array qualification order')
 # The original expected quotation payload remains immutable; no theorem is evaluated.
 check(len(flat)==146 and len(set(flat))==146 and len(arrays)==31,'unique exact export census')
 extras=sorted(closure-set(inv['conservative_source_ancestors']))
 check(len(closure)==152 and len(local)==4,'finite reviewed graph census')
 additional={}
 for f in sorted((C/'evidence/hol-dynamic-stage2-linux-inventory-development-v1').iterdir()):
  check(f.suffix in('.py','.json'),'finite preserved inventory development evidence');b=read(f);additional[str(f.relative_to(R))]={'sha256':digest(b),'bytes':len(b)}
 out={'schema':'hol_dynamic_stage2_linux_source_relation_supplement_v1','source_graph':graph,'source_order':ordering,'stage2_order':targets,'combined_ancestor_order':[n for n in ordering if n in closure],'combined_ancestor_count':len(closure),'baseline_ancestor_count':len(closure-set(targets)),'conditional100_ancestors':[n for n in inv['conditional100']if n in closure],'direct_prior_project_requirements':inv['direct_prior_project_requirements'],'difference_from_initial151_source_ancestor_graph':extras,'local_qualified_names_excluded_from_provider_candidates':local,'external_provider_candidates':providers,'export_arrays':arrays,'ordered146_export_names':flat,'exact_auditor_quotations_match_proposal':True,'original33_sources_can_remain_byte_identical':targets+['Native_dynamic_restore_stage2_prestate','Native_dynamic_restore_stage2_export_audit'],'two_process_control_templates_require_Linux_successors':['Native_dynamic_restore_stage2_admission','Native_dynamic_restore_stage2_server'],'historical_toolchain_and_core_names':reconstruction['toolchain_and_core_units'],'historical_audit_and_lifecycle_names':reconstruction['historical_lifecycle_and_audit_units'],'retained_HOL100_source_contracts':hundred_sources,'preserved_inventory_development_files':additional,'limitations':['The union is a conservative source/historical-initializer relation, not an exact measured Linux artifact or signature closure.','The entire conditional accepted342 origin is proposed; the152 ancestor subset is not a separately authorized runtime baseline.','Local Checker is a functor parameter, not a missing native provider.','All runtime receipts, resource admission, and current tool/provider authentication remain absent.'],'HOL100_acceptance_anchor':None,'actual_Linux_signature_closure':None,'actual_Linux_provider_closure':None,'proof_acceptance':False,'full_port_complete':False}
 for p,row in list(READS.items()):read(Path(p),row['sha256'])
 emit('dependency-and-export-supplement.json',out);emit('supplement-input-pins.json',READS)
 print(json.dumps({'inputs':len(READS),'ancestors':len(closure),'conditional100_ancestors':out['conditional100_ancestors'],'additional_ancestor':extras,'external_candidates':ext,'source_export_arrays':len(arrays),'exact_exports':len(flat),'sha256':digest((O/'dependency-and-export-supplement.json').read_bytes())}))
if __name__=='__main__':main()
