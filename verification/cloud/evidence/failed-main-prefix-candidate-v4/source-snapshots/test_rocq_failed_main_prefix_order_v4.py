#!/usr/bin/env python3
"""Pure retained-log and synthetic-metadata ordering tests; never proof execution."""
import sys
sys.dont_write_bytecode=True
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import rocq_failed_main_prefix_common_v4 as C
from failed_main_prefix_test_support_v4 import fake_only, GOOD_SUMMARY, put, sha
from test_rocq_failed_main_prefix_v4 import Case

CLOUD=Path(__file__).resolve().parent
FIX=CLOUD/'evidence/failed-main-prefix1713-execution-order-diagnosis-v2'
PLAN_SHA='afcf9ecb713be346f1d5c6c184c22b0e864286c07b12a8c587255cf5e225ba05'
LOG_SHA='fcef7d219a42ec9fb6801460092d7cc3afe349307a64562a9029400e255701e2'

def retained():
    assert sha(FIX/'02-source-plan.json')==PLAN_SHA
    assert sha(FIX/'08-command.log')==LOG_SHA
    return json.loads((FIX/'02-source-plan.json').read_text()),(FIX/'08-command.log').read_text()

class OrderTests(unittest.TestCase):
    def setUp(self):
        self.blocker=fake_only();self.blocker.__enter__();self.addCleanup(self.blocker.__exit__,None,None,None)

    def test_actual1713_unique_closure19485_edges_and_different_tie_order(self):
        p,text=retained();order=C.ext.parse_sort(text,p)
        self.assertEqual(len(order),1713);self.assertEqual(len(set(order)),1713)
        self.assertEqual(set(order),set(p['modules']));self.assertEqual(sum(len(v['imports']) for v in p['modules'].values()),19485)
        self.assertEqual(sum(a!=b for a,b in zip(order,p['order'])),1320)
        self.assertNotEqual(order,p['order']);position={n:i for i,n in enumerate(order)}
        self.assertTrue(all(position[d]<position[n] for n,v in p['modules'].items() for d in v['imports']))
        self.assertEqual(p['order'],C.ext.parse_sort(' '.join(n+'.v' for n in p['order']),p))

    def test_alternate_valid_independent_ties(self):
        p={'order':['A','B','Join'],'modules':{'A':{'imports':[]},'B':{'imports':[]},'Join':{'imports':['A','B']}}}
        self.assertEqual(C.ext.parse_sort('B.v A.v Join.v',p),['B','A','Join'])
        self.assertEqual(C.ext.parse_sort('./A.v ./B.v ./Join.v',p),p['order'])

    def test_actual_membership_tokens_and_dependency_order_negatives(self):
        p,text=retained();order=C.ext.parse_sort(text,p)
        edge=next((n,d) for n,v in p['modules'].items() for d in v['imports'])
        swapped=order.copy();a,b=swapped.index(edge[0]),swapped.index(edge[1]);swapped[a],swapped[b]=swapped[b],swapped[a]
        invalid={'missing':order[:-1],'duplicate':order+[order[0]],'extra':order+['InventedModule'],'same_length_duplicate':order[:-1]+[order[0]],'edge_reversed':swapped}
        for name,names in invalid.items():
            with self.subTest(name=name),self.assertRaises(RuntimeError):C.ext.parse_sort(' '.join(n+'.v' for n in names),p)
        for text in ['', 'A.vo', '../A.v', '/tmp/A.v', 'A.v\x00', 'warning: A.v', 'A.v B.v']:
            with self.subTest(text=text),self.assertRaises(RuntimeError):C.ext.parse_sort(text,p)

    def test_graph_missing_dependency_self_edge_and_cycle_rejected(self):
        p={'order':['A','B'],'modules':{'A':{'imports':[]},'B':{'imports':['A']}}}
        for changes in [{'A':['B'],'B':['A']},{'A':['A'],'B':['A']},{'A':[],'B':['Missing']}]:
            q=copy.deepcopy(p)
            for n,deps in changes.items():q['modules'][n]['imports']=deps
            with self.subTest(changes=changes),self.assertRaises(RuntimeError):C.ext.parse_sort('A.v B.v',q)

    def test_common_replay_accepts_actual_log_and_retains_historical_command_order(self):
        plan,text=retained();before=copy.deepcopy(plan)
        with tempfile.TemporaryDirectory(prefix='synthetic-prefix-order-v4-') as tmp:
            build=Path(tmp);prefix=build/'fake-prefix';prefix.mkdir()
            prepared={'build':str(build),'info':{'prefix':str(prefix),'subset_plan':plan,'tool_sha256':{'coqdep':'a'*64,'coqchk':'b'*64}},'request':{'origin_spec':{'path':str(build/'synthetic-spec.json')},'environment_sha256':'c'*64,'producer_sha256':'d'*64},'environment':{'environment':{}}}
            for d in ('environment-applications','environment-results','evidence'):(build/d).mkdir()
            commands=[];seen=[]
            logs={'coqdep_sort':text,'coqdep_adjacency':''.join(n+'.vo: '+n+'.v '+' '.join(d+'.vo' for d in plan['modules'][n]['imports'])+'\n' for n in plan['order']),'recursive_kernel':GOOD_SUMMARY}
            for label in C.ROLES:
                attempt=build/'evidence'/label;attempt.mkdir();(attempt/'command.log').write_text(logs[label])
                row={'label':label,'receipt':str(attempt/'receipt.json'),'receipt_sha256':'e'*64};commands.append(row)
                app=build/'environment-applications'/(label+'.json');put(app,C.application_record(label,prepared,'f'*64,'0'*64))
                put(build/'environment-results'/(label+'.json'),{'schema':'rocq_failed_main_prefix_environment_result_v4','label':label,'application_sha256':sha(app),'receipt':row['receipt'],'receipt_sha256':row['receipt_sha256'],'environment_sha256':prepared['request']['environment_sha256'],'post_environment_unchanged':True,**C.FLAGS})
            class FakeAudit:
                def json(self,path,*args):return json.loads(Path(path).read_text())
                def files(self,root,pattern,expected,**kwargs):
                    assert set(Path(root).glob(pattern))==set(expected)
            def receipt(audit,row,command,cwd,inputs,outputs,tool_hash,limits):
                seen.append((row['label'],command,inputs,limits));return {},Path(row['receipt']).parent
            with patch.object(C,'check_new_receipt',side_effect=receipt),patch.object(C,'owned',side_effect=lambda p,a:p):
                result=C.verify_commands(prepared,'f'*64,'0'*64,commands,FakeAudit())
            self.assertEqual(result['coqdep_sort_order'],C.ext.parse_sort(text,plan));self.assertEqual(plan,before)
            self.assertEqual([row[0] for row in seen],list(C.ROLES))
            for label,command,inputs,limits in seen:
                expected_cmd,expected_inputs,expected_limits=C.command_spec(label,prepared)
                self.assertEqual(command,expected_cmd);self.assertEqual(inputs[:-1],expected_inputs);self.assertEqual(limits,expected_limits)
                if label=='coqdep_sort':self.assertEqual(command[5:],[n+'.v' for n in plan['order']])
                elif label=='coqdep_adjacency':self.assertEqual(command[4:],[n+'.v' for n in plan['order']])
                else:self.assertEqual(command[6:],['ConLeche.'+n for n in plan['targets']])

    def test_completed_auditor_rejects_tampered_claimed_sort_order(self):
        with tempfile.TemporaryDirectory(prefix='synthetic-prefix-result-order-v4-') as tmp:
            c=Case(Path(tmp));result=c.run();self.assertEqual(result['status'],'new_closed_prefix_recursive_kernel_passed',result.get('exception'))
            p=c.build/'failed-main-prefix-result.json';original=copy.deepcopy(result);report=c.audit();p.chmod(0o644)
            self.assertEqual(report['coqdep_sort_order'],result['coqdep_sort_order'])
            for bad in [None,[],list(reversed(result['coqdep_sort_order'])),result['coqdep_sort_order']+['Extra']]:
                changed=copy.deepcopy(original);changed['coqdep_sort_order']=bad;put(p,changed)
                with self.subTest(bad=bad),self.assertRaises(RuntimeError):c.audit()
            missing=copy.deepcopy(original);del missing['coqdep_sort_order'];put(p,missing)
            with self.assertRaises(RuntimeError):c.audit()
            put(p,original);self.assertEqual(c.audit()['coqdep_sort_order'],original['coqdep_sort_order'])

if __name__=='__main__':unittest.main()
