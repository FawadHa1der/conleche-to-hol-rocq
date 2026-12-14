"""Literal source-call inventory only; does not load or execute audited code."""
import ast, hashlib, json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); E=R/'verification/cloud/evidence'; O=Path(__file__).parent
sources={
 'materializer':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
 'helper':(E/'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py','e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'),
 'migration':(E/'persistent-string-promotion-recovery-gate-source-v13/source_migration.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed'),
 'legacy':(E/'launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'),
 'observed_closure':(E/'persistent-string-promotion-recovery-gate-source-v9/observed_input_closure.py','912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9'),
 'guard':(E/'guard-hol-remaining100-completed-audit-v3.py','78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'),
 'post':(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
 'provider':(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/provider.draft09.py','b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3')}
seeds={
 'materializer':['prepare'],
 'helper':['bundle_checks','later_history','v10_historical_checked_map','v10_template_argv','v10_preservation_receipt','v10_collected_pair','v11_generation5_template_argv','v11_generation5_preservation_receipt','v11_generation5_collected_pair','v12_generation6_template_argv','v12_generation6_preservation_receipt','v12_generation6_collected_pair','v13_generation7_template_argv','v13_generation7_preservation_receipt','v13_generation7_collected_pair','v13_representation_checked_map'],
 'migration':['v11_static_provenance','v12_static_provenance'],
 'legacy':['predecessors','verify_recipe'],
 'observed_closure':['v9_validate_observed_input_closure'],
 'guard':['validate_recovery'],
 'post':['validate'],
 'provider':['fixed_post_replay','open_whole_map']}
inventories={};checked={}
for label,(p,h) in sources.items():
 b=p.read_bytes();assert len(b)<=2**20 and hashlib.sha256(b).hexdigest()==h
 checked[str(p)]=h;t=ast.parse(b);definitions={}
 for node in t.body:
  if isinstance(node,ast.FunctionDef):definitions[node.name]=node
  elif isinstance(node,ast.ClassDef):
   for child in node.body:
    if isinstance(child,ast.FunctionDef):definitions[node.name+'.'+child.name]=child
 selected=set();todo=list(seeds[label]);resolved_seeds={}
 while todo:
  name=todo.pop();matches=[name] if name in definitions else [n for n in definitions if n.endswith('.'+name)]
  assert len(matches)==1,(label,name,matches)
  qualified=matches[0]
  if qualified in selected:continue
  selected.add(qualified);resolved_seeds[name]=qualified
  for call in ast.walk(definitions[qualified]):
   if isinstance(call,ast.Call)and isinstance(call.func,ast.Name)and call.func.id in definitions and call.func.id not in selected:todo.append(call.func.id)
 rows={}
 for name in sorted(selected):
  fn=definitions[name];rows[name]={'line':fn.lineno,'end_line':fn.end_lineno,'calls':[{'line':n.lineno,'callee':ast.unparse(n.func),'arguments':ast.unparse(n)[len(ast.unparse(n.func)):]} for n in ast.walk(fn)if isinstance(n,ast.Call)]}
 inventories[label]={'source':{'path':str(p),'sha256':h},'seeds':seeds[label],'local_name_call_closure_only':True,'definitions':rows}
report={'schema':'promotion_v13_remaining_prepare_source_call_inventory_v1','checked_source_metadata':checked,'inventories':inventories,
 'interpretation':'Exact lexical callsites in pinned source. Same-file direct-name calls are followed; dynamic namespace calls, method calls and reader argument values are not evaluated. A listed function is not claimed unexamined in all prior audits; this inventory locates remaining delegated obligations precisely.',
 'remaining_obligations':[
  'MAT.prepare -> legacy predecessors(snapshot,base) -> legacy historical predecessor predicates; original verify_recipe behind V10 migration remains delegated.',
  'MAT.prepare -> legacy v9_validate_observed_input_closure(snapshot,GATE_PATH,memory.pins); semantic lexical observation/alias coverage remains a runtime predicate.',
  'helper.bundle_checks -> provider.fixed_post_replay -> pinned post validator and whole-map guard.validate_recovery; whole HOL archives are logical provider obligations, never newly inferred physical refs.',
  'helper.later_history -> V10/V11/V12 template and preservation-receipt replay; direct caller metadata covered previously does not prove all nested maps.',
  'helper.later_history -> V13 G7 template/receipt predicates: seven exact policy map physical remainders have been inventoried, but semantic union reconstruction and all delegated predicates remain runtime obligations.',
  'helper.v10_historical_checked_map redirects -> legacy migration provenance predicates; V11/V12 static provenance bodies are not discharged by mapping old logical paths to retained before-source refs.'
 ],'required_physical_refs_inferred_from_this_inventory':{},'exhaustive_prepare_closure_proved':False,
 'selected_payloads_read_or_statted':False,'provider_prepare_or_consumer_executed':False,'new_runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
target=O/'remaining-calls.json';b=(json.dumps(report,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
with target.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(target),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)},'source_files':len(checked),'function_count':sum(len(x['definitions'])for x in inventories.values()),'full_port_complete':False},sort_keys=True))
