#!/usr/bin/env python3
"""Independent fixed-point/expanded-closure fixtures; no kernel claims."""
import ast
import builtins
import copy
import hashlib
import json
from pathlib import Path
import socket
import subprocess
from types import SimpleNamespace
from unittest.mock import patch

R=Path('/workspace/conleche-to-hol-rocq');A=R/'verification/cloud/evidence/native-explicit-theorem-transport-source-v1'
O=Path(__file__).resolve().parent
def exact(path,digest):
    b=path.read_bytes();assert hashlib.sha256(b).hexdigest()==digest;return b
model={};exec(compile(exact(A.parent/'native-explicit-theorem-audit-source-v1/source_spec_model.py','0bd958bbb852b228f1fb2d6408dbd7f1717208cd543812d6e39c39a64d7cec10'),'pinned model','exec'),model)
consumer={};exec(compile(exact(A/'transport_consumer.py','55a2b1dd5d642b899970bcdf266242d8c38338fbe351cce6c76d0b7cb75e1afc'),'pinned consumer','exec'),consumer)
m=SimpleNamespace(**model);c=SimpleNamespace(**consumer);results=[]
tree=ast.parse((O/'pure-transport-review.py').read_bytes())
defs=[n for n in tree.body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'fixture functions only','exec'))
with patch.object(builtins,'open',forbidden),patch.object(Path,'open',forbidden),patch.object(subprocess,'Popen',forbidden),patch.object(socket,'socket',forbidden):
    name=m.name('unusedCycle')
    extra=['defnInfo',dict(name=name,levelParams=[],type=['sort',['zero']],value=['const',name,[]],hints=['opaque'],safety='safe',all=[name])]
    rows,contract=fixture(extra)
    check('peer visited fixed point terminates on inventoried self cycle',lambda:run(rows,contract),True)
    extra=copy.deepcopy(extra);extra[1]['all']=[m.name('missingExpanded')]
    rows,contract=fixture(extra)
    check('peer missing nonlogical mutual group member refused globally',lambda:run(rows,contract),message='missing referenced constant')
    def rec(rhs,ctor):
        return ['recInfo',dict(name=m.name('unusedRecursor'),levelParams=[],type=['sort',['zero']],all=[m.name('unusedRecursor')],
            numParams='0',numIndices='0',numMotives='0',numMinors='0',rules=[dict(ctor=ctor,nfields='0',rhs=rhs)],k=False,isUnsafe=False)]
    rows,contract=fixture(rec(['sort',['zero']],m.name('missingConstructor')))
    check('peer missing expanded recursor constructor refused globally',lambda:run(rows,contract),message='missing referenced constant')
    rows,contract=fixture(rec(['const',m.name('missingRHS'),[]],m.EXPECTED_AXIOMS[0]))
    check('peer missing expanded recursor RHS reference refused globally',lambda:run(rows,contract),message='missing referenced constant')
    rows,contract=fixture(rec(['const',c.expected_roots(m)[0],[]],m.EXPECTED_AXIOMS[0]))
    check('peer recursor RHS universe arity checked globally',lambda:run(rows,contract),message='universe application arity')
    rows,contract=fixture(rec(['bvar','0'],m.EXPECTED_AXIOMS[0]))
    check('peer loose recursor RHS bound variable refused globally',lambda:run(rows,contract),message='loose bound variable')
    extra=['defnInfo',dict(name=m.name('unsafeLogical'),levelParams=[],type=['sort',['zero']],value=['sort',['zero']],hints=['opaque'],safety='unsafe',all=[m.name('unsafeLogical')])]
    rows,contract=fixture(extra)
    for r in rows:
        if r.get('kind')=='constant'and r['info'][1]['name']==contract['roots'][0]:
            last=nth_binder(r['info'][1]['value'],5);last[3]=['app',last[3],['const',extra[1]['name'],[]]]
    rebind_roots(rows)
    check('peer rehashed unsafe dependency enters logical closure',lambda:run(rows,contract),message='unsafe/partial logical dependency')
summary={'schema':'native_transport_independent_graph_fixtures_v1','cases':results,'total':len(results),'passed':sum(r['passed']for r in results),'failed':[r for r in results if not r['passed']],
    'actual_Lean_execution':False,'actual_audit_accepted':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'graph-results.json').open('x')as f:json.dump(summary,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:summary[k]for k in ['total','passed','failed']}))
if summary['failed']:raise SystemExit(1)
