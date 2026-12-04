#!/usr/bin/env python3
"""Full synthetic audit regressions for the separately versioned terminal fix."""
import sys
sys.dont_write_bytecode=True
import contextlib
import hashlib
import importlib.util
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

CLOUD=Path(__file__).parent
def load(name,filename):
    spec=importlib.util.spec_from_file_location(name,CLOUD/filename)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
h=load('frozen_stage_temporal_counterexample_harness','test_native_helper_stage_late_mutation_v1.py')
a=load('corrected_source_stage_auditor','review_native_helper_stage_v2.py')

class SyntheticV2(h.SyntheticAudit):
    def __init__(self,base):
        super().__init__(a,base)
        self.tool=self.base/'selected-tool';(self.tool/'bin').mkdir(parents=True)
        (self.tool/'bin/lean').write_text('synthetic pinned compiler bytes; never executed\n')
        (self.tool/'bin/alias').symlink_to('lean')
        self.old=self.base/'accepted-default';self.old.mkdir();(self.old/'Source.lean').write_text('synthetic accepted source\n')
        self.old_evidence=self.base/'accepted-default-evidence';self.old_evidence.mkdir()
        (self.old_evidence/'request.json').write_text('{"synthetic":true}\n')
        self.dependencies={str(self.old_evidence/'request.json'):h.sha(self.old_evidence/'request.json')}
        self.dependency_trees={str(self.tool):True,str(self.old):False,str(self.old_evidence):False}
        self.fixed_controls={}
        for name in ('native-core-build-plan-v1.json','native-core-worker-independent-review-v1.json','hol_evidence.py'):
            path=self.base/name;path.write_text('synthetic frozen default control '+name+'\n')
            self.fixed_controls[name]=path;self.dependencies[str(path)]=h.sha(path)

    def mutate(self,kind):
        if kind in self.fixed_controls:
            self.hits+=1
            with self.fixed_controls[kind].open('ab') as stream:stream.write(b'\n')
            return
        if kind not in ('request','git-alternate','git-symlink','same-size-mtime-source','tool','origin-source','origin-evidence'):
            return super().mutate(kind)
        self.hits+=1
        if kind=='git-alternate':
            path=self.projects['conleche']/'.git/objects/info';path.mkdir(parents=True);(path/'alternates').write_text('/unexpected/object/store')
        elif kind=='git-symlink':(self.projects['conagua']/'.git/redirect').symlink_to(self.base/'missing')
        elif kind=='same-size-mtime-source':
            path=self.projects['conleche']/'Source.lean';st=path.stat();raw=path.read_bytes();path.write_bytes(b'X'+raw[1:]);os.utime(path,ns=(st.st_atime_ns,st.st_mtime_ns))
        else:
            path={'request':self.attempt/'request.json','tool':self.tool/'bin/lean','origin-source':self.old/'Source.lean',
                  'origin-evidence':self.old_evidence/'request.json'}[kind]
            with path.open('ab') as stream:stream.write(b'\n')

    def invoke(self,*args):
        # These provenance leaves are synthetic, just as the default auditor
        # and selected-tool scan in the v1 full-audit counterexamples are fake.
        with (patch.object(a,'dependency_guard_inputs',return_value=(dict(self.dependencies),dict(self.dependency_trees))),
              patch.object(a,'guard_aliases',return_value=[])):
            return super().invoke(*args)

class TerminalClosureTests(unittest.TestCase):
    def setUp(self):
        self.guards=contextlib.ExitStack()
        blocked=lambda *args,**kwargs:(_ for _ in ()).throw(AssertionError('real process/audit/lock/tool scan blocked'))
        for target in ('subprocess.Popen','subprocess.run','subprocess.check_output','os.fork','os.kill','os.killpg',
                       'os.waitid','os.waitpid','os.pidfd_open','fcntl.flock'):
            self.guards.enter_context(patch(target,side_effect=blocked))
        for obj,name in ((a.c.core,'git'),(a.c.core,'verify_distribution'),(a.c.defaults,'reaudit'),
                         (a.c.r,'processes'),(a.c.r,'process_info'),(a.c,'tool_state')):
            self.guards.enter_context(patch.object(obj,name,side_effect=blocked))

    def tearDown(self):self.guards.close()

    def test_full_synthetic_audit_passes_and_retains_original_anchors(self):
        with tempfile.TemporaryDirectory() as directory:
            f=SyntheticV2(directory);result=f.invoke()
            self.assertTrue(result['source_staging_authenticated'])
            self.assertEqual(result['schema'],'native_helper_source_stage_audit_v2')
            self.assertEqual(result['auditor_sha256'],f.self_sha)
            self.assertEqual(result['stage_sha256'],f.receipt['outputs'][str(f.control/'stage.json')])
            self.assertEqual(result['sources_sha256'],f.receipt['outputs'][str(f.control/'sources.json')])
            self.assertEqual(len(result['terminal_closure']['trees']),5)

    def test_all_late_persistent_mutations_are_rejected(self):
        kinds=('source','git','log','raw','request','started','extra-control','extra-build','extra-cache',
               'same-byte-source','same-byte-dir','evidence-extra','git-alternate','git-symlink',
               'same-size-mtime-source','tool','origin-source','origin-evidence','auditor','stage','sources',
               'native-core-build-plan-v1.json','native-core-worker-independent-review-v1.json','hol_evidence.py')
        for hook in ('prerequisite','origin','final-receipt'):
            for kind in kinds:
                with self.subTest(hook=hook,kind=kind),tempfile.TemporaryDirectory() as directory:
                    f=SyntheticV2(directory)
                    with self.assertRaises((ValueError,FileNotFoundError)):f.invoke(hook,kind)
                    self.assertEqual(f.hits,1)

    def test_return_performs_no_fresh_hash_or_provenance_call_after_terminal_guard(self):
        with tempfile.TemporaryDirectory() as directory:
            f=SyntheticV2(directory);finished={'value':False};original_guard=a.terminal_guard;original_sha=a.c.sha
            def terminal(spec):
                result=original_guard(spec);finished['value']=True;return result
            def hashed(path):
                if finished['value']:raise AssertionError('fresh hash after terminal closure')
                return original_sha(path)
            with patch.object(a,'terminal_guard',side_effect=terminal),patch.object(a.c,'sha',side_effect=hashed):result=f.invoke()
            self.assertTrue(finished['value']);self.assertEqual(result['auditor_sha256'],f.self_sha)

    def test_filesystem_guard_rejects_added_empty_directory_and_file_replacement(self):
        for kind in ('directory','replacement','symlink'):
            with self.subTest(kind=kind),tempfile.TemporaryDirectory() as directory:
                root=Path(directory);path=root/'source';path.write_text('same bytes')
                spec=a.capture_guard({str(path):h.sha(path)},{str(root):False},[])
                if kind=='directory':(root/'empty').mkdir()
                elif kind=='replacement':path.unlink();path.write_text('same bytes')
                else:(root/'redirect').symlink_to(root/'not-present')
                with self.assertRaises(ValueError):a.terminal_guard(spec)

    def test_tool_symlink_must_stay_within_selected_tree(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);tree=root/'tool';tree.mkdir();(root/'outside').write_text('outside')
            (tree/'escape').symlink_to(root/'outside')
            with self.assertRaisesRegex(ValueError,'escapes prefix'):a.capture_guard({},{str(tree):True},[])

    def test_dependency_collector_keeps_both_chains_and_checks_paths_before_scan(self):
        for malformed in (None,'output-escape','output-other-phase','extra-input','input-output-collision',
                          'evidence-name','evidence-receipt','report-hash','receipt-hash'):
            with self.subTest(malformed=malformed),tempfile.TemporaryDirectory() as directory:
                proof=Path(directory);plan={'default_audits':{}};origins={};core_plan={'phases':[]};review={'phases':[]}
                fixed={}
                for name in ('native-core-build-plan-v1.json','native-core-worker-independent-review-v1.json','hol_evidence.py'):
                    path=proof/name;path.write_text('synthetic pinned default control');fixed[str(path)]=h.sha(path)
                for phase in ('conleche','conagua'):
                    attempt=proof/'native-core-jobs-v1'/phase/('20261204T000000-'+'b'*32);attempt.mkdir(parents=True)
                    output=proof/'native-core-attempts'/phase;output.mkdir(parents=True)
                    for name in ('phase.json','artifacts.json'):h.write(output/name,{'synthetic':True})
                    h.write(attempt/'request.json',{'synthetic':True})
                    inputs=proof/(phase+'-input');inputs.write_text('synthetic input')
                    child=['/synthetic/python','-I','-B','/synthetic/worker','--output',str(output)]
                    expected_outputs=[str(output/name) for name in ('phase.json','artifacts.json')]
                    argv=['/synthetic/python','-I','/synthetic/runner','--cwd',str(a.c.ROOT),'--evidence',str(attempt.parent),
                          '--input',str(inputs),'--output',expected_outputs[0],'--output',expected_outputs[1],'--',*child]
                    core_plan['phases'].append({'phase':phase,'command_argv':argv})
                    review['phases'].append({'phase':phase,'command_inputs_sha256':{str(inputs):h.sha(inputs)}})
                    receipt={'schema':1,'status':'command_passed_not_proof_accepted','exit_code':0,'failure':None,
                        'finished_utc':'2026-12-04T00:00:01+00:00','proof_acceptance':False,'full_port_complete':False,
                        'command':child,'cwd':str(a.c.ROOT),'expected_outputs':expected_outputs,
                        'runner_sha256':a.c.FROZEN['linux_job.py'],'inputs':{str(inputs):h.sha(inputs)},
                        'outputs':{str(output/name):h.sha(output/name) for name in ('phase.json','artifacts.json')},
                        'evidence_files':{'request.json':h.sha(attempt/'request.json')}}
                    if phase=='conagua' and malformed=='output-escape':
                        receipt['outputs']={str(proof/'outside'/Path(path).name):digest for path,digest in receipt['outputs'].items()}
                    if phase=='conagua' and malformed=='output-other-phase':
                        receipt['outputs']={str(proof/'native-core-attempts/other'/Path(path).name):digest for path,digest in receipt['outputs'].items()}
                    if phase=='conagua' and malformed=='extra-input':receipt['inputs'][str(proof/'extra-input')]='a'*64
                    if phase=='conagua' and malformed=='input-output-collision':receipt['inputs'][expected_outputs[0]]=receipt['outputs'][expected_outputs[0]]
                    if phase=='conagua' and malformed=='evidence-name':receipt['evidence_files']={'../request.json':'a'*64}
                    if phase=='conagua' and malformed=='evidence-receipt':receipt['evidence_files']['receipt.json']='a'*64
                    h.write(attempt/'receipt.json',receipt)
                    report={'receipt':str(attempt/'receipt.json'),'receipt_sha256':h.sha(attempt/'receipt.json')}
                    if phase=='conagua' and malformed=='receipt-hash':report['receipt_sha256']='0'*64
                    report_path=proof/(phase+'-audit.json');h.write(report_path,report)
                    plan['default_audits'][phase]={'path':str(report_path),'sha256':h.sha(report_path)}
                    if phase=='conagua' and malformed=='report-hash':plan['default_audits'][phase]['sha256']='0'*64
                    origins[phase]=proof/'accepted'/phase
                # The frozen report-semantic gate is the explicit fake leaf;
                # production exact-buffer parsing and canonical path collection
                # run here. There are no full tree/tool scans in this collector.
                contracts=a.derive_default_contracts(core_plan,review)
                with (patch.object(a,'default_control_contracts',return_value=(dict(fixed),contracts)),
                      patch.object(a.c,'PROOF',proof),patch.object(a.c,'origins',return_value=origins),
                      patch.object(a.c.r.protocol,'check_prerequisite_summaries',return_value={'fake':True}),
                      patch.object(a,'_tree',side_effect=AssertionError('collector must not scan trees'))):
                    if malformed:
                        with self.assertRaises(ValueError):a.dependency_guard_inputs(plan)
                    else:
                        files,trees=a.dependency_guard_inputs(plan)
                        self.assertEqual(len(trees),8)
                        self.assertEqual(sum(trees.values()),2)
                        self.assertEqual(len(files),15)
                        for name,digest in fixed.items():self.assertEqual(files[name],digest)

    def test_default_control_loader_requires_all_three_fixed_pins(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);worker=root/'worker.py';worker.write_text('synthetic frozen worker')
            core_plan={'worker':{'frozen':str(worker)},'phases':[]};review={'phases':[]}
            for phase in ('conleche','conagua'):
                item=root/(phase+'-input');item.write_text('synthetic input')
                output=root/phase;child=['python','worker','--output',str(output)]
                argv=['python','-I','runner','--cwd',str(root),'--evidence',str(root/(phase+'-evidence')),
                      '--input',str(item),'--output',str(output/'phase.json'),'--output',str(output/'artifacts.json'),'--',*child]
                core_plan['phases'].append({'phase':phase,'command_argv':argv})
                review['phases'].append({'phase':phase,'command_inputs_sha256':{str(item):h.sha(item)}})
            h.write(root/'native-core-build-plan-v1.json',core_plan)
            h.write(root/'native-core-worker-independent-review-v1.json',review)
            (root/'hol_evidence.py').write_text('synthetic evidence source; never imported')
            with (patch.object(a.c,'CLOUD',root),patch.object(a.c.MEMORY,'PLAN_SHA',h.sha(root/'native-core-build-plan-v1.json')),
                  patch.object(a.c.MEMORY,'SOURCE_REVIEW_SHA',h.sha(root/'native-core-worker-independent-review-v1.json')),
                  patch.object(a.c.MEMORY,'EVIDENCE_SHA',h.sha(root/'hol_evidence.py')),
                  patch.object(a.c.MEMORY,'WORKER_SHA',h.sha(worker))):
                files,contracts=a.default_control_contracts()
                self.assertEqual(set(files),{str(root/name) for name in ('native-core-build-plan-v1.json','native-core-worker-independent-review-v1.json','hol_evidence.py','worker.py')})
                self.assertEqual(set(contracts),{'conleche','conagua'})
                (root/'hol_evidence.py').write_text('changed')
                with self.assertRaises(ValueError):a.default_control_contracts()

    def test_anchor_collision_is_not_hidden_by_dictionary_merging(self):
        files={};a.add_anchor(files,'/tmp/synthetic-anchor','a'*64)
        a.add_anchor(files,'/tmp/synthetic-anchor','a'*64)
        with self.assertRaises(ValueError):a.add_anchor(files,'/tmp/synthetic-anchor','b'*64)
        with self.assertRaises(ValueError):a.add_anchor(files,'/tmp/../other','a'*64)

if __name__=='__main__':unittest.main()
