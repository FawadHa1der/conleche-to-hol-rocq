"""Narrow successor: force exact failed direct42707 root/raw metadata closure."""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;P=H.parent
def main():
 b=(P/'recovery_operational_v12.draft.py').read_bytes();assert hashlib.sha256(b).hexdigest()=='648dd444e1d8dab0b3e6f4561ccc809f49a770e38752273e47ea1ff6dd783358'
 old=b.decode();needle="        argv=['env',*[k+'='+v for k,v in sorted(proposal['runtime_environment'].items())],*proposal['runner_argv_after_preservation_and_verified_copy']]"
 assert old.count(needle)==1
 new=old.replace(needle,"        v12_direct42707_raw_closure(inputs,spec,receipt,collection,observation,legacy,history)\n"+needle)+(H/'raw-closure.py').read_text()
 tree=ast.parse(new);prior=ast.parse(old)
 changed=[]
 for node in prior.body:
  if isinstance(node,(ast.FunctionDef,ast.ClassDef)):
   candidate=next(n for n in tree.body if isinstance(n,type(node))and n.name==node.name)
   if ast.dump(node,include_attributes=False)!=ast.dump(candidate,include_attributes=False):changed.append(node.name)
 assert changed==['v12_direct_diagnostic']
 raw=new.encode()
 with(H/'recovery_operational_v12.draft.py').open('xb')as f:f.write(raw)
 report={'schema':'persistent_string_promotion_v12_failed_direct_raw_closure_derivation_v1','baseline_sha256':hashlib.sha256(b).hexdigest(),'candidate_sha256':hashlib.sha256(raw).hexdigest(),'changed_existing_definitions':changed,'one_added_call_and_one_new_exact_helper':True,'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 with(H/'derivation.json').open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
 print(json.dumps(report,sort_keys=True))
if __name__=='__main__':main()
