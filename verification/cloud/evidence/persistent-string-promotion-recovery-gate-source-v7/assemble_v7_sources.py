"""Source-only deterministic assembly before freeze; never runs either entry."""
from pathlib import Path
import ast
import hashlib
import json
import re

HERE=Path(__file__).resolve().parent
C=HERE.parents[1]
E=C/'evidence'
PLAN=C/'persistent-string-promotion-launcher-candidate-v7.json'
sha=lambda raw:hashlib.sha256(raw).hexdigest()
plan=json.loads(PLAN.read_bytes())
helper=HERE/'recovery_operational_v7.py'
plan['modules']['recovery']['sha256']=sha(helper.read_bytes())
plan['source_inputs'][str(helper)]=plan['modules']['recovery']['sha256']
PLAN.write_text(json.dumps(plan,indent=2,sort_keys=True)+'\n')
plan_sha=sha(PLAN.read_bytes())


def rewrite_constant(source,name,value):
    replacement=name+" = '"+value+"'"
    source,count=re.subn(r'^'+re.escape(name)+r"\s*=\s*'[0-9a-f]{64}'$",replacement,source,flags=re.M)
    assert count==1,(name,count)
    return source


def assemble(base_name,base_sha,fragment_name,output_name):
    base=(E/base_name).read_bytes();assert sha(base)==base_sha
    footer=b"if __name__=='__main__':main()\n";assert base.count(footer)==1
    prefix=base.replace(footer,b'')
    fragment=(HERE/fragment_name).read_bytes()
    raw=prefix+b'\n'+fragment+b"\n\nif __name__=='__main__':main_v7()\n"
    old=ast.parse(base);new=ast.parse(raw)
    assert ast.dump(ast.Module(body=old.body[:-1],type_ignores=[]),include_attributes=False)==ast.dump(ast.Module(body=new.body[:len(old.body)-1],type_ignores=[]),include_attributes=False)
    olddefs={n.name:ast.dump(n,include_attributes=False)for n in old.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    newdefs={n.name:ast.dump(n,include_attributes=False)for n in new.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    assert all(newdefs[k]==v for k,v in olddefs.items())
    p=E/output_name;p.write_bytes(raw);assert p.read_bytes()==raw
    return {'path':str(p),'sha256':sha(raw),'bytes':len(raw),'preserved_definitions':len(olddefs),
            'all_V6_module_prefix_AST_unchanged':True}


p=HERE/'outer_v7_additions.py';p.write_text(rewrite_constant(p.read_text(),'V7_PLAN_SHA',plan_sha))
outer=assemble('launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
               'outer_v7_additions.py','launch-persistent-string-promotion-actual-v7.py')
p=HERE/'guard_v7_additions.py';s=p.read_text();s=rewrite_constant(s,'V7_PLAN_SHA',plan_sha);s=rewrite_constant(s,'V7_OUTER_SHA',outer['sha256'])
needle=r"('recovery':\{'path':str\(CLOUD/'evidence/persistent-string-promotion-recovery-gate-source-v7/recovery_operational_v7.py'\),'sha256':')[0-9a-f]{64}('\},)"
s,count=re.subn(needle,lambda m:m.group(1)+plan['modules']['recovery']['sha256']+m.group(2),s);assert count==1
p.write_text(s)
guard=assemble('run-persistent-string-promotion-guard-v6.py','0b82cb6077fcac3e02fab68fe303c076a98b8ddfc46c7648cf217c0a07831700',
               'guard_v7_additions.py','run-persistent-string-promotion-guard-v7.py')
print(json.dumps({'plan_sha256':plan_sha,'helper_sha256':plan['modules']['recovery']['sha256'],
                  'outer':outer,'guard':guard,'actual_anchors_null':all(v is None for v in plan['actual_anchors'].values()),
                  'execution_authorization':False,'full_port_complete':False},sort_keys=True))
