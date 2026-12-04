"""Source and accepted-metadata preparation only; never imports proof producers."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4]
C=ROOT/'verification/cloud'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def js(p):return json.loads(p.read_text())
def write(p,value):
 with p.open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
design=js(C/'hol-after-242-reconstruction-design-v2.json')
prior=Path('/workspace/.proof-native/hol-linux-static32-v1')
r=js(prior/'static32-result.json')
pins={str(ROOT/p):h for p,h in design['input_pins'].items()}
for name in ['hol-after-242-reconstruction-design-v2.json','evidence/hol-after-242-root-source-v2/review.json',
 'hol-static32-actual-milestone-v1.json','evidence/hol-static32-completed-audit-v1/report.json',
 'evidence/hol-static32-completed-audit-v1/execution.json','evidence/hol-static32-independent-actual-v1/review.json',
 'evidence/hol-static32-independent-actual-v1/raw-review.json','evidence/hol-static32-actual-preservation-v1/archive-manifest.json',
 'static32-linux-plan-v1.json','rebuild_hol_static32.py','review_hol_static32_v3.py']:
 p=C/name;pins[str(p)]=sha(p)
for p in (prior/'static32-result.json',prior/'static32-ledger.json'):
 # Both fixed identities were supplied by root and independently reviewed.
 pins[str(p)]={'static32-result.json':'d8095cd7a238210092cd36dafdfa244d41bbceda491d1bbf38384f993ca9f389',
 'static32-ledger.json':'ddbd51a5804cd364b10ae21f6f0c6fc180d4fe9f38f83af3ec77d71e566a77dd'}[p.name]
rows=[];exports=[];cohorts=[]
for co in design['cohorts']:
 ledger=js(ROOT/co['exact_export_ledger'])
 assignments=sorted([b for s in co['sources'] for b in s['exact_export_bindings']],key=lambda b:b['ledger_index'])
 for e,b in zip(ledger,assignments):
  assert e['name']==b['name'];exports.append({**e,'source_binding':b['source_binding'],'cohort':co['cohort']})
 for s in co['sources']:
  rows.append({'unit':s['unit'],'source':str(ROOT/s['source']),'source_sha256':s['source_sha256'],
    'compiled_filename':s['compiled_filename'],
    'opens':s.get('proposed_reconstructed_ordered_opens',['Hol_fast','Con_leche']),
    'namespace_scope':'filtered historical ordered opens' if 'proposed_reconstructed_ordered_opens'in s else 'historical implicit Hol_fast/Con_leche; original literal source opens retained',
    'dependencies':[x for x in s['recorded_runtime_dependencies'] if not x.startswith('Stdlib')]+s['literal_source_open_dependencies'],
    'cohort':co['cohort']})
 cohorts.append({k:co[k] for k in ['cohort','source_count','expected_export_count','exact_export_ledger','exact_export_ledger_sha256','export_ownership_producer','export_ownership_producer_sha256','export_ownership_variable']})
# Last four historical compiler-open evidence is kept separate from source selection.
last_scope=[]
for name in ['hol-native-promise-protocol-build-proposal-v4.json','hol-native-promise-protocol-build-proposal-v13.json',
 'hol-native-promise-protocol-build-v13.py','hol-native-promise-force-source3gib-build-proposal-v1.json',
 'hol-native-promise-force-cache-build-proposal-v1.json','hol-native-dynamic-restore-stage1-build-proposal-v1.json']:
 p=ROOT/'verification/logs'/name;pins[str(p)]=sha(p);last_scope.append(str(p))
for p in [Path('/usr/bin/env'),Path('/bin/sh')]:
 pins[str(p)]=sha(p)
ancestor=[]
for key in ['core_build','foundation_build','checker5_build','base32_build','base64_build','relational11_build','table21_build','checked_parts56_build','checked_parts4_build']:
 b=Path(r[key]);stem='bootstrap' if key=='core_build' else key[:-6];rp=b/(stem+'-result.json')
 ancestor.append({'build':str(b),'result':str(rp),'result_sha256':r['inputs'][str(rp)],'ledger_stem':'core'if key=='core_build'else stem})
ancestor.append({'build':str(prior),'result':str(prior/'static32-result.json'),'result_sha256':pins[str(prior/'static32-result.json')],'ledger_stem':'static32'})
oldlink=next(x['command']for x in r['commands']if x['label']=='link')
data={'schema':'hol_remaining100_contract_v1','status':'source_only_not_ready_or_accepted','full_port_complete':False,'ready':False,'accepted':False,
 'prefix':r['prefix'],'static32_build':str(prior),'ancestor_builds':ancestor,'pin_paths':pins,'sources':rows,'exports':exports,'cohorts':cohorts,
 'prior_math_units':design['prospective_prefix_source_units'],'prior_link_command':oldlink,
 'last_four_namespace_evidence':last_scope,'source_count':100,'export_count':516,'prospective_math_prefix':342,
 'runtime_seconds':1200,'compile_link_seconds':90,'objinfo_seconds':30,'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,
 'scope':'Fresh mathematical prefix242 plus 100 unchanged selected sources; not historical registry446, stage2, or full port acceptance.'}
identities={}
for path in [Path('/usr/bin/env'),Path('/bin/sh'),*[Path(r['prefix'])/'bin'/t for t in ('ocamlc','ocamlobjinfo','ocamlrun','camlp5r')]]:
 canonical=str(path.resolve(strict=True));digest=r['inputs'][canonical]if canonical in r['inputs']else pins[str(path)]
 identities[str(path)]={'canonical_path':canonical,'sha256':digest}
data['selected_executable_identities']=identities
assert len(rows)==100 and len(exports)==516 and len(set(e['name']for e in exports))==516
write(C/'remaining100-contract-v1.json',data)
pre=(C/'static32_prestate.ml').read_text().replace('Static32','Remaining100')
(C/'remaining100_prestate.ml').write_text(pre)
ml='open Hol_fast\nlet exports = [\n'+''.join('  ('+json.dumps(e['name'])+','+e['source_binding']+');\n'for e in exports)+']\n'
ml+='''let () =
  if List.length exports <> 516 then failwith "CLOUD REMAINING100 export count";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("CLOUD REMAINING100 open export " ^ name);
    Printf.printf "CLOUD_REMAINING100_EXPORT\\t%s\\t%s\\n%!" name
      (Native_foundation_export_audit.native_export_hex (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  Printf.printf "CLOUD_REMAINING100_EXPORTS_PASS exports=516\\n%!"
'''
(C/'remaining100_exports.ml').write_text(ml)
state=(C/'static32_ledger.ml').read_text().replace('Static32','Remaining100').replace('STATIC32','REMAINING100')
state=state.replace('Native_static32_export_audit.native_static32_exports','Remaining100_exports.exports').replace('exports=137','exports=516')
(C/'remaining100_ledger.ml').write_text(state)
print(json.dumps({'contract_sha256':sha(C/'remaining100-contract-v1.json'),'sources':len(rows),'exports':len(exports),'proof_processes_executed':False}))
