"""Fictional pure-machine fixtures; never imports the operational adapter."""
import ast
import copy
import json
from pathlib import Path
import unittest

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
D=C/'evidence/hol-dynamic-stage2-linux-supervisor-source-v1'
tree=ast.parse((C/'hol_stage2_linux_supervisor_v1.py').read_text())
assert all(isinstance(n,(ast.Import,ast.Assign,ast.Expr,ast.FunctionDef,ast.ClassDef))for n in tree.body)
assert all(a.name in ('copy','math','re')for n in tree.body if isinstance(n,ast.Import)for a in n.names)
ns={};exec(compile(tree,'<pure-supervisor>','exec'),ns)
Supervisor=ns['Supervisor'];POLICY=ns['POLICY']
G=2**30
IMAGE={'path':'/fictional/ocamlrun','dev':1,'ino':2,'size':3,'mtime_ns':4,'ctime_ns':5,'sha256':'a'*64}
NONCE='b'*64;REQUEST='c'*64;VALIDATION='d'*64
def mem(headroom=16*G):
    return {'host_total_bytes':32*G,'host_available_bytes':headroom,'effective_headroom_bytes':headroom,
            'scope':'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable',
            'cgroups':[{'path':'/fictional/cgroup','usage_bytes':0,'limits_bytes':{'memory.max':None,'memory.high':None},'events':{'oom':0,'oom_kill':0}}]}
def row(pid,parent,group=None,state='S',rss=1024,status=0):
    group=pid if group is None else group
    return {'pid':pid,'ppid':parent,'pgrp':group,'session':group,'start_ticks':pid*100,'state':state,'rss_bytes':rss,'wait_status':status}
def engine():return Supervisor(1,10,IMAGE,NONCE,REQUEST,10,mem(),16*G)
def observe(e,rows,t):return e.observe(rows,{r['pid']:IMAGE for r in rows if r['state']!='Z'},mem(),16*G,t)
def identification(phase,pid,parent):return [phase,str(pid),str(parent),NONCE,REQUEST]
def before_terminal_shutdown():
    e=engine();base=row(10,1);proof=row(11,10);terminal=row(12,11)
    observe(e,[base],.01);e.acknowledge('baseline',identification('baseline',10,1),VALIDATION,.015)
    observe(e,[base,row(11,10,10)],.05)
    observe(e,[base,proof],.09);e.acknowledge('proof',identification('admission',11,10),VALIDATION,.095)
    e.audited(VALIDATION,identification('postaudit-ready',11,10),.095)
    observe(e,[base,proof,row(12,11,11)],.13)
    observe(e,[base,proof,terminal],.17)
    return e,base,proof,terminal
def successful():
    e,base,proof,terminal=before_terminal_shutdown()
    e.acknowledge('terminal',identification('terminal-ready',12,11),VALIDATION,.18)
    observe(e,[base,proof,row(12,11,state='Z')],.21);e.zombie('terminal')
    observe(e,[base,proof],.25)
    e.reaped_child('terminal',['12','exit=0',NONCE,REQUEST],[base,proof])
    observe(e,[base,row(11,10,state='Z')],.29);e.zombie('proof')
    observe(e,[base],.33);e.reaped_child('proof',['11','exit=0',NONCE,REQUEST],[base])
    observe(e,[row(10,1,state='Z')],.37);e.zombie('baseline');e.baseline_wait(10,0)
    return e,e.finish([],mem(),16*G,.4)

class PureSupervisorTests(unittest.TestCase):
    def test_complete_three_process_lifecycle(self):
        e,result=successful()
        self.assertEqual(result['status'],'runtime_collected_not_proof_accepted')
        self.assertEqual(e.reaped,{'baseline','proof','terminal'})
        self.assertEqual(len(result['zombies']),3)
        self.assertFalse(result['external_supervisor_exit_collected'])
        self.assertFalse(result['proof_acceptance']);self.assertFalse(result['full_port_complete'])
    def test_inherited_then_exact_own_groups(self):
        e,*_=before_terminal_shutdown()
        self.assertEqual(e.transitioned,{'proof','terminal'})
        self.assertEqual(e.groups,{'baseline':(10,10),'proof':(11,11),'terminal':(12,12)})
        self.assertEqual(e.samples[-1]['per_group_rss_bytes'],{'10':1024,'11':1024,'12':1024})
    def test_global_union_cap(self):
        e,base,proof,terminal=before_terminal_shutdown()
        for r in (base,proof,terminal):r['rss_bytes']=G//2
        with self.assertRaises(ValueError):observe(e,[base,proof,terminal],.20)
        self.assertIsNotNone(e.failure)
    def test_unknown_child_refused_and_cleanup_only(self):
        e,base,proof,terminal=before_terminal_shutdown();extra=row(13,11)
        with self.assertRaises(ValueError):observe(e,[base,proof,terminal,extra],.20)
        self.assertNotIn(13,e.known)
        e.failed('unknown child',[base,proof,terminal,extra])
        self.assertIn((13,1300),e.termination_only)
        self.assertNotIn(13,e.known)
    def test_pid_reuse_refused(self):
        e,base,proof,terminal=before_terminal_shutdown();proof['start_ticks']+=1
        with self.assertRaises(ValueError):observe(e,[base,proof,terminal],.20)
    def test_second_setsid_refused(self):
        e,base,proof,terminal=before_terminal_shutdown();proof.update(pgrp=99,session=99)
        with self.assertRaises(ValueError):observe(e,[base,proof,terminal],.20)
    def test_wrong_runtime_frame_refused(self):
        e=engine();image=dict(IMAGE);image['ino']=20
        with self.assertRaises(ValueError):e.observe([row(10,1)],{10:image},mem(),16*G,.01)
    def test_fresh_ack_and_fail_latch(self):
        e=engine();observe(e,[row(10,1)],.01)
        with self.assertRaises(ValueError):e.acknowledge('baseline',identification('baseline',10,1),VALIDATION,.2)
        with self.assertRaises(ValueError):e.acknowledge('baseline',identification('baseline',10,1),VALIDATION,.02)
    def test_ack_before_setsid_refused(self):
        e=engine();observe(e,[row(10,1)],.01);e.acknowledge('baseline',identification('baseline',10,1),VALIDATION,.02)
        observe(e,[row(10,1),row(11,10,10)],.05)
        with self.assertRaises(ValueError):e.acknowledge('proof',identification('admission',11,10),VALIDATION,.06)
    def test_missing_independent_zombie_refused(self):
        e,*_=before_terminal_shutdown();e.acknowledge('terminal',identification('terminal-ready',12,11),VALIDATION,.18)
        with self.assertRaises(ValueError):e.zombie('terminal')
    def test_no_failure_completion_without_waits(self):
        e=engine();observe(e,[row(10,1)],.01);e.failed('fixture',[row(10,1)])
        with self.assertRaises(ValueError):e.finish([],mem(),16*G,.03,[])
    def test_failure_terminal_status_coverage(self):
        e=engine();observe(e,[row(10,1)],.01);e.failed('fixture',[row(10,1)])
        result=e.finish([],mem(),16*G,.03,[{'pid':10,'start_ticks':1000,'wait_status':9,'observation':'host_wait','reaped':True}])
        self.assertEqual(result['status'],'failed_collected')
    def test_nonterminal_wait_statuses(self):
        for status in (0xffff,0x137f,0x80):
            with self.subTest(status=status),self.assertRaises(ValueError):ns['terminal_status'](status)
    def test_sampling_deadline(self):
        e=engine();observe(e,[row(10,1)],.01)
        with self.assertRaises(ValueError):observe(e,[row(10,1)],.2)
    def test_reap_requires_latest_validated_resource_table(self):
        e,base,proof,_=before_terminal_shutdown();e.acknowledge('terminal',identification('terminal-ready',12,11),VALIDATION,.18)
        observe(e,[base,proof,row(12,11,state='Z')],.21);e.zombie('terminal')
        observe(e,[base,proof],.25);base['rss_bytes']=2*G
        with self.assertRaises(ValueError):e.reaped_child('terminal',['12','exit=0',NONCE,REQUEST],[base,proof])
    def test_final_headroom_in_minimum(self):
        e,_=successful();result=e.finish([],mem(8*G),16*G,.45)
        self.assertEqual(result['minimum_headroom_bytes'],8*G)
    def test_operational_adapter_not_activated_by_main(self):
        tree=ast.parse((C/'hol_stage2_linux_runtime_v1.py').read_text())
        self.assertFalse(any(isinstance(n,ast.If)for n in tree.body))
        function=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='activate')
        self.assertEqual(len(function.body),1);self.assertIsInstance(function.body[0],ast.Raise)
        self.assertTrue(any(isinstance(n,ast.FunctionDef)and n.name=='_supervise_bound'for n in tree.body))
    def test_failure_held_zombie_absence_has_no_parent_success_claim(self):
        e,base,proof,_=before_terminal_shutdown()
        e.acknowledge('terminal',identification('terminal-ready',12,11),VALIDATION,.18)
        observe(e,[base,proof,row(12,11,state='Z')],.21);e.zombie('terminal')
        observe(e,[base,proof],.25);e.failed('parent report publication interrupted',[base,proof])
        waits=[{'pid':pid,'start_ticks':pid*100,'wait_status':9 if pid!=12 else 0,'observation':'host_wait' if pid!=12 else 'host_held_zombie_then_absent','reaped':True}for pid in (10,11,12)]
        result=e.finish([],mem(),16*G,.3,waits)
        self.assertEqual(result['status'],'failed_collected')
        self.assertNotIn('terminal',e.reaped)
        self.assertFalse(result['proof_acceptance'])
    def test_failure_absence_without_observed_zombie_refused(self):
        e,base,proof,terminal=before_terminal_shutdown();e.failed('fixture',[base,proof,terminal])
        waits=[{'pid':pid,'start_ticks':pid*100,'wait_status':9 if pid!=12 else 0,'observation':'host_wait' if pid!=12 else 'host_held_zombie_then_absent','reaped':True}for pid in (10,11,12)]
        with self.assertRaises(ValueError):e.finish([],mem(),16*G,.3,waits)
    def test_proc_stat_exact_wait_status(self):
        fields=['0']*50;fields[0]='Z';fields[1]='1';fields[2]='10';fields[3]='10';fields[19]='1000';fields[21]='0';fields[49]='256'
        self.assertEqual(ns['parse_stat']('10 (with (nested) name) '+' '.join(fields),10,4096)['wait_status'],256)

if __name__=='__main__':
    result=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(PureSupervisorTests))
    report={'schema':'hol_stage2_linux_supervisor_pure_fixtures_v3','tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'all_passed':result.wasSuccessful(),'actual_processes_observed_or_launched':False,'actual_resources_observed':False,'execution_authorized':False,'full_port_complete':False}
    with (D/'pure-supervisor-tests-v3.json').open('x')as out:json.dump(report,out,indent=2,sort_keys=True);out.write('\n')
    raise SystemExit(0 if result.wasSuccessful()else 1)
