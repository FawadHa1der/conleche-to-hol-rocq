"""Fixture-only parser/receipt/snapshot/source-contract tests; no proof jobs."""
import ast
import copy
import hashlib
import inspect
import json
import os
from pathlib import Path
import socket
import tempfile
import unittest
from unittest.mock import patch

import hol_remaining100_contract_v1 as c
import hol_remaining100_evidence_v3 as e
import hol_remaining100_toolchain_frame_v1 as toolchain
from hol_remaining100_snapshot_v2 import Snapshot
import hol_remaining100_snapshot_v2 as snapshot_module
import review_hol_remaining100_v3 as audit


def hx(s):return s.encode().hex()
def js(path,value):path.write_text(json.dumps(value,sort_keys=True))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
BOOL='t4:bool[]';T='c1:T'+BOOL
TYPES=[['0',hx('bool'),'0'],['1',hx('fun'),'2']]
CONSTANTS=[['0',hx('T'),hx(BOOL)]]
TERMS={'AXIOM':[{'free_variables':0,'conclusion_encoding':T}]*3,
       'DEFINITION':[{'free_variables':0,'conclusion_encoding':T}]*1555,
       'REWRITE':[{'free_variables':0,'conclusion_encoding':T}]*34}
PRIOR_LINE='CLOUD_STATIC32_PASS exports=137 axioms=3 definitions=1555 rewrites=34 new_definitions=32\n'
EXPECTED=[{'name':f'N{i}','conclusion_hex':hx(T),'source_binding':f'U.N{i}','cohort':'fixture'}for i in range(516)]
PRIOR={'audit_lines_sha256':hashlib.sha256(PRIOR_LINE.encode()).hexdigest(),'audit_line_count':1,
       'terms':TERMS,'state':{'TYPE':TYPES,'CONSTANT':CONSTANTS}}


def fixture_log():
    lines=[PRIOR_LINE.rstrip('\n')]+['CLOUD_REMAINING100_EXPORT\t'+r['name']+'\t'+r['conclusion_hex']for r in EXPECTED]
    lines+=['CLOUD_REMAINING100_EXPORTS_PASS exports=516']+['CLOUD_REMAINING100_CLOSED\t'+r['name']+'\t0\t0'for r in EXPECTED]
    for kind,terms in TERMS.items():
        for i,row in enumerate(terms):lines.append(f'CLOUD_REMAINING100_TERM\t{kind}\t{i}\t0\t0\t'+hx(T))
    for kind,rows in [('TYPE',TYPES),('CONSTANT',CONSTANTS)]:
        lines += ['CLOUD_REMAINING100_'+kind+'\t'+'\t'.join(row)for row in rows]
    return '\n'.join(lines+['CLOUD_REMAINING100_PASS exports=516 axioms=3 definitions=1555 rewrites=34 new_definitions=0'])+'\n'


class Isolated(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.root=Path(self.temp.name)
        self.patches=[patch('subprocess.Popen',side_effect=AssertionError('process forbidden')),
                      patch('subprocess.run',side_effect=AssertionError('process forbidden')),
                      patch('os.system',side_effect=AssertionError('shell forbidden')),
                      patch('os.fork',side_effect=AssertionError('fork forbidden')),
                      patch('fcntl.flock',side_effect=AssertionError('proof lock forbidden'))]
        for p in self.patches:p.start()
    def tearDown(self):
        for p in self.patches:p.stop()
        self.temp.cleanup()


class SnapshotTests(Isolated):
    def test_regular_tree_and_finish(self):
        p=self.root/'x';p.write_text('x');s=Snapshot();s.tree(self.root);s.file(p);s.finish()
        with self.assertRaises(ValueError):s.file(p)
    def test_late_source_object_executable(self):
        for name in ['source.ml','object.cmo','ocamlc','command.log','request.json','result.json','ledger.json','helper.py']:
            with self.subTest(name=name):
                p=self.root/name;p.write_text('before');s=Snapshot();s.file(p);s.file(p);p.write_text('after')
                with self.assertRaises(ValueError):s.finish()
    def test_add_ordinary_file(self):
        s=Snapshot();s.tree(self.root);(self.root/'late.cmi').write_text('late')
        with self.assertRaises(ValueError):s.finish()
    def test_same_bytes_new_inode(self):
        p=self.root/'x';p.write_text('same');s=Snapshot();s.file(p);q=self.root/'q';q.write_text('same');q.replace(p)
        with self.assertRaises(ValueError):s.finish()
    def test_file_alias_and_root_alias(self):
        real=self.root/'real';real.mkdir();(real/'x').write_text('ok');alias=self.root/'root-alias';alias.symlink_to(real,target_is_directory=True)
        (real/'file-alias').symlink_to(real/'x');s=Snapshot();s.tree(alias);s.finish()
    def test_alias_retarget(self):
        a=self.root/'a';b=self.root/'b';a.write_text('same');b.write_text('same');p=self.root/'link';p.symlink_to(a);s=Snapshot();s.file(p);p.unlink();p.symlink_to(b)
        with self.assertRaises(ValueError):s.finish()
    def test_same_target_ancestor_alias_recreated(self):
        a=self.root/'a';a.mkdir();(a/'x').write_text('x');p=self.root/'alias';p.symlink_to(a,target_is_directory=True);s=Snapshot();s.file(p/'x');p.unlink();p.symlink_to(a,target_is_directory=True)
        with self.assertRaises(ValueError):s.finish()
    def test_nested_directory_alias_mutated_and_added_descendants(self):
        outside=self.root/'outside';outside.mkdir();(outside/'original.cma').write_text('x');inside=self.root/'inside';inside.mkdir();(inside/'pkg').symlink_to(outside,target_is_directory=True)
        for mutation in ['mutate','add']:
            with self.subTest(mutation=mutation):
                if mutation=='mutate':(outside/'original.cma').write_text('changed')
                else:(outside/'new.cmi').write_text('new')
                with self.assertRaises(ValueError):Snapshot().tree(inside)
    def test_late_directory_alias(self):
        s=Snapshot();inside=self.root/'inside';outside=self.root/'outside';inside.mkdir();outside.mkdir();s.tree(inside);(inside/'pkg').symlink_to(outside,target_is_directory=True)
        with self.assertRaises(ValueError):s.finish()
    def late_identity(self,kind):
        inside=self.root/'inside';inside.mkdir();outside=self.root/'outside';outside.mkdir()
        (inside/'original').write_text('original');s=Snapshot();s.tree(inside)
        original=snapshot_module.identity;triggered=False
        def mutate(path):
            nonlocal triggered
            if not triggered and inspect.currentframe().f_back.f_code.co_name=='finish':
                triggered=True
                if kind=='file':(inside/'late.cmi').write_text('late')
                elif kind=='fifo':os.mkfifo(inside/'late-fifo')
                else:(inside/'pkg').symlink_to(outside,target_is_directory=True)
            return original(path)
        with patch.object(snapshot_module,'identity',side_effect=mutate):
            # unittest.mock adds its own frame; use the direct replacement so
            # this targets finish's identity pass, not earlier hash bindings.
            with patch.object(snapshot_module,'identity',new=mutate):
                with self.assertRaises(ValueError):s.finish()
        self.assertTrue(triggered)
    def test_membership_added_during_final_identity_pass(self):self.late_identity('file')
    def test_fifo_added_during_final_identity_pass(self):self.late_identity('fifo')
    def test_nested_alias_added_during_final_identity_pass(self):self.late_identity('alias')
    def test_fifo_refused_before_open(self):
        p=self.root/'fifo';os.mkfifo(p)
        with patch('os.open',side_effect=AssertionError('special must not be opened')):
            with self.assertRaises(ValueError):Snapshot().file(p)
    def test_fifo_alias_refused_before_open(self):
        p=self.root/'fifo';os.mkfifo(p);alias=self.root/'alias';alias.symlink_to(p)
        with patch('os.open',side_effect=AssertionError('special must not be opened')):
            with self.assertRaises(ValueError):Snapshot().json(alias)
    def test_socket_refused(self):
        sock=socket.socket(socket.AF_UNIX);sock.bind(str(self.root/'socket'))
        try:
            with self.assertRaises(ValueError):Snapshot().tree(self.root)
        finally:sock.close()
    def test_late_fifo_after_cached_read(self):
        p=self.root/'x';p.write_text('x');s=Snapshot();s.file(p);p.unlink();os.mkfifo(p)
        with patch('os.open',side_effect=AssertionError('special must not be opened')):
            with self.assertRaises(ValueError):s.finish()


class ParserTests(Isolated):
    def parse(self,text):
        p=self.root/'log';p.write_text(text);return c.audit_log(Snapshot(),p,EXPECTED,PRIOR,'a'*64)
    def test_valid_exact_exports_state(self):
        result=self.parse(fixture_log());self.assertEqual(result['terms'],TERMS);self.assertEqual(len(result['exports']),516)
    def test_missing_duplicate_reordered_markers(self):
        text=fixture_log()
        bad=[text.replace('CLOUD_REMAINING100_EXPORTS_PASS exports=516\n',''),
             text.replace('CLOUD_REMAINING100_EXPORTS_PASS exports=516','CLOUD_REMAINING100_EXPORTS_PASS exports=516\nCLOUD_REMAINING100_EXPORTS_PASS exports=516'),
             text.replace(PRIOR_LINE,''),text+'extra\n',PRIOR_LINE+text,
             text.replace('CLOUD_REMAINING100_PASS exports=516','CLOUD_REMAINING100_PASS exports=515')]
        for t in bad:
            with self.subTest(case=t[-90:]):
                with self.assertRaises(ValueError):self.parse(t)
    def test_changed_order_or_export_term(self):
        text=fixture_log()
        for t in [text.replace('EXPORT\tN0\t','EXPORT\tN1\t',1),text.replace(hx(T),hx('v1:x'+BOOL),1)]:
            with self.assertRaises(ValueError):self.parse(t)
    def test_nonempty_hypotheses_or_frees(self):
        text=fixture_log()
        for t in [text.replace('CLOSED\tN0\t0\t0','CLOSED\tN0\t1\t0'),text.replace('CLOSED\tN0\t0\t0','CLOSED\tN0\t0\t1'),text.replace('TERM\tAXIOM\t0\t0\t0','TERM\tAXIOM\t0\t1\t0')]:
            with self.assertRaises(ValueError):self.parse(t)
    def test_changed_state_tail_registry_type(self):
        text=fixture_log()
        for t in [text.replace('TERM\tDEFINITION\t0\t0\t0\t'+hx(T),'TERM\tDEFINITION\t0\t0\t1\t'+hx('v1:x'+BOOL)),
                  text.replace('CONSTANT\t0\t'+hx('T')+'\t'+hx(BOOL),'CONSTANT\t0\t'+hx('T')+'\t'+hx('v1:a')),
                  text.replace('TYPE\t0\t'+hx('bool')+'\t0','TYPE\t0\t'+hx('bool')+'\t1')]:
            with self.assertRaises(ValueError):self.parse(t)
    def test_bad_encoding_negative_count_extra_columns_exception(self):
        text=fixture_log()
        for t in [text.replace(hx(T),'a',1),text.replace('new_definitions=0','new_definitions=-1'),text.replace('TYPE\t0\t'+hx('bool')+'\t0','TYPE\t0\t'+hx('bool')+'\t0\textra'),text.replace(PRIOR_LINE,PRIOR_LINE+'Exception: test\n')]:
            with self.assertRaises(ValueError):self.parse(t)
    def test_unregistered_constant(self):
        with self.assertRaises(ValueError):c.validate_state({'TYPE':TYPES,'CONSTANT':CONSTANTS,'TERM':[]},[['x',hx('c1:X'+BOOL)]])
    def test_wrong_application_type(self):
        with self.assertRaises(ValueError):c.Decoder(('a('+T+')('+T+')').encode()).term()


def memory():
    return {'host_total_bytes':30*2**30,'host_available_bytes':20*2**30,
      'scope':'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable',
      'cgroups':[{'path':'/fixture','usage_bytes':2**30,'limits_bytes':{'memory.max':30*2**30,'memory.high':None},'events':{'oom':0,'oom_kill':0}}],
      'effective_headroom_bytes':20*2**30}


class ReceiptTests(Isolated):
    def fixture(self):
        attempt=self.root/'attempt';attempt.mkdir();source=self.root/'source';source.write_text('source');exe=self.root/'exe';exe.write_text('exe');out=self.root/'out';out.write_text('out')
        command=[str(exe),'arg'];inputs={str(source):sha(source)};outputs={str(out):sha(out)}
        policy={'timeout_seconds':90,'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,'sampling_seconds':0.1,
          'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap','warning':'sampling is not an allocation reservation or hard cgroup limit'}
        request={'schema':1,'started_utc':'2026-01-01T00:00:00+00:00','command':command,'cwd':str(self.root),'executable':{'path':str(exe),'sha256':sha(exe)},'exit_code':None,'expected_outputs':[str(out)],'failure':None,'full_port_complete':False,'inputs':inputs,'policy':policy,'proof_acceptance':False,'runner_sha256':c.RUNNER_SHA,'scope':'command execution evidence only','status':'not_started'}
        leader={'pid':100,'pgrp':100,'ppid':1,'start_ticks':1,'rss_bytes':100,'state':'R'}
        js(attempt/'request.json',request);js(attempt/'admission.json',memory());js(attempt/'final-memory.json',memory());(attempt/'command.log').write_text('ok\n');(attempt/'samples.jsonl').write_text(json.dumps({'elapsed_seconds':1,'memory':memory(),'members':[leader]})+'\n')
        receipt={**request,'status':'command_passed_not_proof_accepted','exit_code':0,'outputs':outputs,'leader':leader,'elapsed_seconds':2,'minimum_headroom_bytes':20*2**30,'sampled_peak_group_rss_bytes':100,'finished_utc':'2026-01-01T00:00:02+00:00','children_peak_rss_kib':1,'children_peak_scope':'Linux cumulative child rusage for this runner process'}
        receipt['evidence_files']={p.name:sha(p)for p in attempt.iterdir()};js(attempt/'receipt.json',receipt)
        entry={k:receipt[k]for k in ('status','command','cwd','executable','runner_sha256','outputs')};entry.update(label='compile',attempt=str(attempt),receipt_sha256=sha(attempt/'receipt.json'),inputs_sha256=c.mapping_sha(inputs))
        return attempt,entry,receipt
    def test_valid_receipt(self):
        a,entry,r=self.fixture();got,n=e.verify_command(Snapshot(),entry);self.assertEqual(n,1);self.assertEqual(got,r)
    def test_forged_status_missing_receipt_and_raw_hash(self):
        a,entry,r=self.fixture();entry['status']='failed'
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),entry)
        entry['status']=r['status'];(a/'command.log').write_text('changed')
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),entry)
        (a/'receipt.json').unlink()
        with self.assertRaises(FileNotFoundError):e.verify_command(Snapshot(),entry)
    def test_extra_raw_evidence_member(self):
        a,entry,r=self.fixture();(a/'extra').write_text('extra')
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),entry)
    def test_late_artifact_and_log_after_receipt_validation(self):
        a,entry,r=self.fixture();s=Snapshot();e.verify_command(s,entry);(self.root/'source').write_text('late')
        with self.assertRaises(ValueError):s.finish()
    def test_growing_inputs_must_be_exact(self):
        a,entry,r=self.fixture()
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),entry,growing={})
    def test_resource_wrong_summary_oom_or_process_group(self):
        a,entry,r=self.fixture()
        for key,value in [('sampled_peak_group_rss_bytes',101),('minimum_headroom_bytes',19*2**30)]:
            bad=copy.deepcopy(r);bad[key]=value
            with self.assertRaises(ValueError):e.verify_resource_evidence(Snapshot(),a,bad)
        sample=json.loads((a/'samples.jsonl').read_text());sample['members'][0]['pgrp']=101;(a/'samples.jsonl').write_text(json.dumps(sample)+'\n')
        with self.assertRaises(ValueError):e.verify_resource_evidence(Snapshot(),a,r)
    def test_request_environment_or_executable_tamper(self):
        a,entry,r=self.fixture();request=json.loads((a/'request.json').read_text());request['command']=['env','injected'];js(a/'request.json',request)
        r['evidence_files']['request.json']=sha(a/'request.json');js(a/'receipt.json',r);entry['receipt_sha256']=sha(a/'receipt.json')
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),entry)


class SourceTests(Isolated):
    def test_exact_source_ownership_without_native_scan(self):
        s=Snapshot();data=c.load_contract(s);sources,exports=c.source_contract(s,data);s.finish()
        self.assertEqual((len(sources),len(exports)),(100,516));self.assertEqual(sum('.'not in r['name']for r in exports),10)
    def test_recipe_exact_environment_and_prefix(self):
        s=Snapshot();data=c.load_contract(s)
        prefix=Path(data['prefix']);core={'stdlib':str(prefix/'lib/ocaml'),'package_dirs':{'zarith':str(prefix/'lib/zarith'),'camlp5':str(prefix/'lib/camlp5')}}
        rows=c.recipe(data,self.root,core);self.assertEqual(len(rows),106)
        for row in rows:
            self.assertEqual(row['command'][:2],['/usr/bin/env','-i']);self.assertTrue(row['underlying_executable'].startswith(str(prefix/'bin')))
            self.assertNotIn('LD_PRELOAD',row['child_environment']);self.assertEqual(row['child_environment']['HOME'],str(self.root/'runtime-home'))
        old=data['prior_link_command'];prior=old[old.index('zarith.cma')+1:-2]
        link=rows[-3]['command'];self.assertEqual(link[link.index('zarith.cma')+1:link.index('zarith.cma')+1+len(prior)],prior)
        self.assertEqual(rows[-1]['seconds'],1200)
    def test_no_producer_import_in_auditor_pure_closure(self):
        for name in ['review_hol_remaining100_v3.py','hol_remaining100_snapshot_v2.py','hol_remaining100_contract_v1.py','hol_remaining100_evidence_v3.py','hol_remaining100_toolchain_frame_v1.py','hol_export_ownership_v1.py']:
            tree=ast.parse((c.CLOUD/name).read_text())
            imports=[n.module for n in ast.walk(tree)if isinstance(n,ast.ImportFrom)]+[a.name for n in ast.walk(tree)if isinstance(n,ast.Import)for a in n.names]
            self.assertFalse(any('rebuild_'in str(x)or x in ('subprocess','linux_job')for x in imports))
    def test_expected_directory_members_reject_extras(self):
        self.assertEqual(audit.expected_members(['x','a/b'],['tmp']),{'x','a','a/b','tmp'})



class CompletedPipelineTests(Isolated):
    """Exercise the final auditor over fictional completed evidence only.

    Source/predecessor/recipe trust anchors are fixture callbacks. The actual
    receipt/resource parser, new-ledger parser and terminal Snapshot run; the
    fixtures do not represent a compiled theorem or grant any proof acceptance.
    """
    def fixture(self):
        cloud=self.root/'cloud';cloud.mkdir();build=self.root/'build';build.mkdir();dest=self.root/'evidence';dest.mkdir();old=self.root/'old';old.mkdir()
        (build/'runtime-home').mkdir();(build/'runtime-tmp').mkdir()
        prefix=self.root/'prefix';(prefix/'bin').mkdir(parents=True)
        for name in ('ocamlc','ocamlobjinfo','ocamlrun','camlp5r'):(prefix/'bin'/name).write_text(name)
        (prefix/'lib').mkdir();(prefix/'lib/findlib.conf').write_text('fictional complete-frame extra')
        fixture_frame,fixture_inventory=frame_fixture(prefix)
        toolchain.validate_definition(fixture_frame,fixture_inventory)
        for name in ['rebuild_hol_remaining100_v3.py','hol_remaining100_snapshot_v2.py','hol_remaining100_contract_v1.py','hol_remaining100_evidence_v3.py','hol_remaining100_toolchain_frame_v1.py','hol_export_ownership_v1.py',*c.CONTROL_NAMES]:
            (cloud/name).write_text(name)
        source=cloud/'source.ml';source.write_text('fixture source')
        sources=[{'unit':'Fixture','opens':[],'compiled_filename':'fixture.ml','source':str(source)}]
        for name,path in [('fixture.ml',source),*[(n,cloud/n)for n in c.CONTROL_NAMES]]:(build/name).write_bytes(path.read_bytes())
        priorlog=old/'command.log';priorlog.write_text('fixture prior')
        previous={'inputs':{str(p):sha(p)for p in (prefix/'bin').iterdir()},'replay_attempt':str(old)}
        (old/'static32-result.json').write_text('old result');(old/'static32-ledger.json').write_text('old ledger')
        data={'sources':sources,'prefix':str(prefix),'ancestor_builds':[],'static32_build':str(old),'pin_paths':{str(old/'static32-result.json'):sha(old/'static32-result.json'),str(old/'static32-ledger.json'):sha(old/'static32-ledger.json')}}
        pins={str(p):sha(p)for p in cloud.iterdir()if p.name!='rebuild_hol_remaining100_v3.py'}
        commands=[]
        for i in range(106):
            outputs=[str(build/f'unit{i}.cmo')]if i<104 else []
            commands.append({'label':str(i),'command':[str(prefix/'bin/ocamlc'),str(i)],'underlying_executable':str(prefix/'bin/ocamlc'),'child_environment':{},'outputs':outputs,'seconds':1200 if i==105 else 30 if i==104 else 90})
        plan={'source_and_helper_pins':pins,'build_dir':str(build),'evidence_dir':str(dest),'recipe':commands,'toolchain_frame':toolchain.boundary()}
        js(cloud/'remaining100-linux-plan-v3.json',plan);plansha=sha(cloud/'remaining100-linux-plan-v3.json');driversha=sha(cloud/'rebuild_hol_remaining100_v3.py')
        base={**previous['inputs'],**data['pin_paths'],**pins,str(cloud/'rebuild_hol_remaining100_v3.py'):driversha,str(cloud/'remaining100-linux-plan-v3.json'):plansha}
        base[str(prefix/'lib/findlib.conf')]=sha(prefix/'lib/findlib.conf')
        for name in ['fixture.ml',*c.CONTROL_NAMES]:base[str(build/name)]=sha(build/name)
        environment={'fixture':'cleared'}
        with patch.object(audit,'PLAN_SHA',plansha),patch.object(c,'child_environment',return_value=environment):
            bound=audit.boundary(data,build,dest,plan)
        js(build/'inputs.json',{**bound,'status':'not_passed','inputs':base,'commands':[]})
        entries=[];growing=dict(base)
        for i,cmd in enumerate(commands):
            attempt=dest/f'attempt{i}';attempt.mkdir()
            outputs={}
            for path in cmd['outputs']:Path(path).write_text('object '+str(i));outputs[path]=sha(Path(path))
            policy={'timeout_seconds':cmd['seconds'],'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,'sampling_seconds':0.1,
                'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap','warning':'sampling is not an allocation reservation or hard cgroup limit'}
            request={'schema':1,'started_utc':'2026-01-01T00:00:00+00:00','command':cmd['command'],'cwd':str(build),'executable':{'path':str(prefix/'bin/ocamlc'),'sha256':sha(prefix/'bin/ocamlc')},'exit_code':None,'expected_outputs':cmd['outputs'],'failure':None,'full_port_complete':False,'inputs':dict(growing),'policy':policy,'proof_acceptance':False,'runner_sha256':c.RUNNER_SHA,'scope':'command execution evidence only','status':'not_started'}
            leader={'pid':100,'pgrp':100,'ppid':1,'start_ticks':1,'rss_bytes':100,'state':'R'}
            js(attempt/'request.json',request);js(attempt/'admission.json',memory());js(attempt/'final-memory.json',memory())
            (attempt/'command.log').write_text(fixture_log()if i==105 else 'ok\n');(attempt/'samples.jsonl').write_text(json.dumps({'elapsed_seconds':1,'memory':memory(),'members':[leader]})+'\n')
            receipt={**request,'status':'command_passed_not_proof_accepted','exit_code':0,'outputs':outputs,'leader':leader,'elapsed_seconds':2,'minimum_headroom_bytes':20*2**30,'sampled_peak_group_rss_bytes':100,'finished_utc':'2026-01-01T00:00:02+00:00','children_peak_rss_kib':1,'children_peak_scope':'Linux cumulative child rusage for this runner process'}
            receipt['evidence_files']={p.name:sha(p)for p in attempt.iterdir()};js(attempt/'receipt.json',receipt)
            entry={k:receipt[k]for k in ('status','command','cwd','executable','runner_sha256','outputs')};entry.update(label=cmd['label'],attempt=str(attempt),receipt_sha256=sha(attempt/'receipt.json'),inputs_sha256=c.mapping_sha(growing));entries.append(entry);growing.update(outputs)
        ledger=c.audit_log(Snapshot(),dest/'attempt105/command.log',EXPECTED,PRIOR,bound['static32_ledger_sha256']);js(build/'remaining100-ledger.json',ledger)
        result={**bound,'status':c.STATUS,'inputs':growing,'commands':entries,'replay_attempt':str(dest/'attempt105'),'objinfo_attempt':str(dest/'attempt104'),'ledger_sha256':sha(build/'remaining100-ledger.json')};js(build/'remaining100-result.json',result)
        realcommand=e.verify_command
        def command(s,entry,expected,growing,build):
            c.require(entry['command']==expected['command']and entry['label']==expected['label'],'fixture exact recipe')
            r,n=realcommand(s,entry,growing=growing)
            e.check_policy(r,expected['seconds']);return r,n
        def predecessor(s,d):
            for p,h in {**previous['inputs'],**data['pin_paths']}.items():s.file(p,h)
            s.file(priorlog);return previous,{}, {'accepted_command_count':0,'resource_samples':0,
                'toolchain_frame_inputs':toolchain.authenticate(s,d)}
        patches=[patch.object(c,'CLOUD',cloud),patch.object(c,'load_contract',return_value=data),patch.object(c,'source_contract',return_value=(sources,EXPECTED)),
          patch.object(c,'recipe',return_value=commands),patch.object(c,'child_environment',return_value=environment),patch.object(c,'read_prior',return_value=PRIOR),
          patch.object(e,'predecessor',side_effect=predecessor),patch.object(e,'verify_command',side_effect=command),patch.object(audit,'PLAN_SHA',plansha),patch.object(audit,'PRODUCER_SHA',driversha),
          patch.object(toolchain,'load_definition',return_value=(fixture_frame,{}))]
        return cloud,build,dest,patches
    def run_fixture(self,mutate=None):
        cloud,build,dest,patches=self.fixture()
        realaudit=c.audit_log
        def late(*args):
            answer=realaudit(*args)
            if mutate:mutate(cloud,build,dest)
            return answer
        patches.append(patch.object(c,'audit_log',side_effect=late))
        for p in patches:p.start()
        try:return audit.verify(build,dest)
        finally:
            for p in reversed(patches):p.stop()
    def test_complete_fictional_pipeline(self):
        report=self.run_fixture();self.assertEqual(report['new_command_count'],106);self.assertEqual(report['exact_closed_exports'],516)
    def test_late_mutation_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(build/'unit0.cmo').write_text('late object')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_raw_log_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(dest/'attempt0/command.log').write_text('late rawlog')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_ordinary_file_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(build/'new.cmi').write_text('late interface')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_helper_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(cloud/'hol_remaining100_snapshot_v2.py').write_text('late helper')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_result_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(build/'remaining100-result.json').write_text('{}')
        with self.assertRaises(ValueError):self.run_fixture(mutation)

    def test_late_source_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(cloud/'source.ml').write_text('late source')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_executable_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(self.root/'prefix/bin/ocamlrun').write_text('late executable')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_request_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(dest/'attempt0/request.json').write_text('{}')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_ledger_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(build/'remaining100-ledger.json').write_text('{}')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_toolchain_extra_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(self.root/'prefix/lib/findlib.conf').write_text('changed late config')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_unrecorded_toolchain_file_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(self.root/'prefix/lib/unrecorded.cmi').write_text('late')
        with self.assertRaises(ValueError):self.run_fixture(mutation)
    def test_late_unrecorded_toolchain_directory_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(self.root/'prefix/lib/empty-extra').mkdir()
        with self.assertRaises(ValueError):self.run_fixture(mutation)

    def test_late_nested_alias_after_last_parser_callback(self):
        def mutation(cloud,build,dest):(build/'runtime-tmp/pkg').symlink_to(self.root/'prefix',target_is_directory=True)
        with self.assertRaises(ValueError):self.run_fixture(mutation)




class StrictJSONTests(Isolated):
    def test_valid_json_types_preserved(self):
        value=snapshot_module.strict_json_loads('{"integer":1,"float":1.0,"flag":false,"word":"NaN"}')
        self.assertIs(type(value['integer']),int);self.assertIs(type(value['float']),float);self.assertIs(value['flag'],False)
    def test_duplicate_keys_at_any_depth_and_escaped_alias(self):
        for raw in ['{"schema":999,"schema":1}', '{"a":{"schema":1,"schema":1}}',
                    '[{"x":0,"x":1}]', '{"schema":1,"\\u0073chema":1}']:
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError):snapshot_module.strict_json_loads(raw)
    def test_nonfinite_literals_and_overflow_at_any_depth(self):
        for raw in ['NaN','Infinity','-Infinity','1e999','-1e999','{"nested":[NaN]}','{"nested":{"x":1e999}}']:
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError):snapshot_module.strict_json_loads(raw)
    def test_snapshot_metadata_uses_strict_decoder(self):
        p=self.root/'metadata.json'
        for raw in ['{"x":0,"x":1}','{"unused":NaN}','{"unused":1e999}']:
            p.write_text(raw)
            with self.assertRaises(ValueError):Snapshot().json(p)
    def test_structural_equality_does_not_coerce_primitives(self):
        for a,b in [(False,0),(0,0.0),(True,1),({'x':[0]},{'x':[0.0]})]:
            self.assertFalse(snapshot_module.same_json(a,b))
        self.assertTrue(snapshot_module.same_json({'x':[0,False,0.1]}, {'x':[0,False,0.1]}))


class StrictReceiptTests(ReceiptTests):
    def persist(self,attempt,entry,receipt,request):
        js(attempt/'request.json',request);receipt['evidence_files']['request.json']=sha(attempt/'request.json')
        js(attempt/'receipt.json',receipt);entry['receipt_sha256']=sha(attempt/'receipt.json')
    def reject_fields(self,field,value,request_also=False):
        a,en,r=self.fixture();q=json.loads((a/'request.json').read_text());r[field]=value
        if request_also:q[field]=value
        self.persist(a,en,r,q)
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),en)
    def test_boolean_exit_zero_rejected(self):self.reject_fields('exit_code',False)
    def test_float_exit_zero_rejected(self):self.reject_fields('exit_code',0.0)
    def test_boolean_schema_rejected(self):self.reject_fields('schema',True,True)
    def test_float_schema_rejected(self):self.reject_fields('schema',1.0,True)
    def test_request_only_boolean_schema_rejected(self):
        a,en,r=self.fixture();q=json.loads((a/'request.json').read_text());q['schema']=True;self.persist(a,en,r,q)
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),en)
    def test_request_only_numeric_false_scope_rejected(self):
        a,en,r=self.fixture();q=json.loads((a/'request.json').read_text());q['proof_acceptance']=0;self.persist(a,en,r,q)
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),en)
    def test_float_policy_integer_rejected(self):
        a,en,r=self.fixture();q=json.loads((a/'request.json').read_text());q['policy']['timeout_seconds']=90.0;r['policy']['timeout_seconds']=90.0;self.persist(a,en,r,q)
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),en)
    def test_request_only_float_resource_cap_rejected(self):
        a,en,r=self.fixture();q=json.loads((a/'request.json').read_text());q['policy']['rss_cap_bytes']=float(2**30);self.persist(a,en,r,q)
        with self.assertRaises(ValueError):e.verify_command(Snapshot(),en)
    def duplicate(self,filename,key,value):
        a,en,r=self.fixture();p=a/filename;p.write_text('{'+json.dumps(key)+':'+json.dumps(value)+','+p.read_text()[1:])
        if filename!='receipt.json':r['evidence_files'][filename]=sha(p);js(a/'receipt.json',r)
        en['receipt_sha256']=sha(a/'receipt.json')
        with self.assertRaisesRegex(ValueError,'duplicate JSON object key'):e.verify_command(Snapshot(),en)
    def test_duplicate_request_schema_rejected(self):self.duplicate('request.json','schema',999)
    def test_duplicate_receipt_exit_rejected(self):self.duplicate('receipt.json','exit_code',37)
    def test_duplicate_sample_elapsed_rejected(self):self.duplicate('samples.jsonl','elapsed_seconds',9000)
    def test_duplicate_admission_memory_rejected(self):self.duplicate('admission.json','host_available_bytes',0)
    def test_duplicate_final_memory_rejected(self):self.duplicate('final-memory.json','host_available_bytes',0)
    def test_nonfinite_unused_sample_value_rejected(self):
        a,en,r=self.fixture();p=a/'samples.jsonl';p.write_text('{"unused":NaN,'+p.read_text()[1:]);r['evidence_files'][p.name]=sha(p);js(a/'receipt.json',r);en['receipt_sha256']=sha(a/'receipt.json')
        with self.assertRaisesRegex(ValueError,'nonfinite JSON'):e.verify_command(Snapshot(),en)
    def test_overflowing_unused_sample_value_rejected(self):
        a,en,r=self.fixture();p=a/'samples.jsonl';p.write_text('{"unused":1e999,'+p.read_text()[1:]);r['evidence_files'][p.name]=sha(p);js(a/'receipt.json',r);en['receipt_sha256']=sha(a/'receipt.json')
        with self.assertRaisesRegex(ValueError,'nonfinite JSON'):e.verify_command(Snapshot(),en)


class StrictCompletedPipelineTests(CompletedPipelineTests):
    def changed_pipeline(self,attack):
        cloud,build,dest,patches=self.fixture();rp=dest/'attempt0/receipt.json';r=json.loads(rp.read_text())
        result_path=build/'remaining100-result.json';result=json.loads(result_path.read_text())
        if attack=='boolean_exit':r['exit_code']=False
        elif attack=='duplicate_request':
            p=dest/'attempt0/request.json';p.write_text('{"schema":999,'+p.read_text()[1:]);r['evidence_files'][p.name]=sha(p)
        elif attack=='initial_numeric_false':
            p=build/'inputs.json';v=json.loads(p.read_text());v['full_port_complete']=0;js(p,v)
        elif attack=='ledger_float_count':
            p=build/'remaining100-ledger.json';v=json.loads(p.read_text());v['terms']['AXIOM'][0]['free_variables']=0.0;js(p,v);result['ledger_sha256']=sha(p)
        else:raise AssertionError(attack)
        js(rp,r);result['commands'][0]['receipt_sha256']=sha(rp);js(result_path,result)
        for p in patches:p.start()
        try:
            with self.assertRaises(ValueError):audit.verify(build,dest)
        finally:
            for p in reversed(patches):p.stop()
    def test_completed_boolean_exit_rejected(self):self.changed_pipeline('boolean_exit')
    def test_completed_duplicate_request_rejected(self):self.changed_pipeline('duplicate_request')
    def test_completed_initial_numeric_false_rejected(self):self.changed_pipeline('initial_numeric_false')
    def test_completed_ledger_float_count_rejected(self):self.changed_pipeline('ledger_float_count')




def frame_fixture(prefix):
    files={};directories=[]
    for root in ('bin','lib'):
        for p in sorted((prefix/root).rglob('*')):
            name=str(p.relative_to(prefix))
            if p.is_dir()and not p.is_symlink():directories.append(name);continue
            files[name]={'kind':'symlink'if p.is_symlink()else'regular',
                'canonical_relative':str(p.resolve().relative_to(prefix)),
                'link_target':os.readlink(p)if p.is_symlink()else None,'sha256':sha(p)}
    inv={'prefix':str(prefix),'full_port_complete':False,'sha256':{n:r['sha256']for n,r in files.items()}}
    frame={'schema':'hol_remaining100_selected_toolchain_frame_v1','prefix':str(prefix),
        'roots':['bin','lib'],'directories':sorted(directories),'files':files,
        'installation_inventory':{'path':'/FICTIONAL/inventory.json','sha256':'a'*64},
        'provenance':{'path':'/FICTIONAL/provenance.json','sha256':'b'*64},
        'historical_alias_identity_claimed':False,'current_full_payload_authentication':False,
        'actual_payload_capture':None,'proof_acceptance':False,'full_port_complete':False}
    return frame,inv

class ToolchainFrameTests(Isolated):
    def fixture(self):
        prefix=self.root/'prefix';(prefix/'bin').mkdir(parents=True);(prefix/'lib/pkg').mkdir(parents=True)
        (prefix/'bin/tool.opt').write_text('fictional tool bytes')
        (prefix/'bin/tool').symlink_to('tool.opt')
        (prefix/'lib/findlib.conf').write_text('fictional config')
        (prefix/'lib/pkg/unit.cmi').write_text('fictional interface bytes')
        f,i=frame_fixture(prefix);toolchain.validate_definition(f,i)
        return prefix,f,i
    def test_valid_complete_frame(self):
        p,f,i=self.fixture();s=Snapshot();inputs=toolchain.check_frame(s,f);s.finish()
        self.assertEqual(len(inputs),3);self.assertEqual(len(s.trees),2)
    def test_historical_input_conflict_not_overwritten(self):
        self.assertRaises(ValueError,toolchain.merge_inputs,{'x':'a'*64},{'x':'b'*64})
        self.assertEqual(toolchain.merge_inputs({'x':'a'*64},{'x':'a'*64,'y':'b'*64}),{'x':'a'*64,'y':'b'*64})
    def test_expected_inventory_digest_mismatch(self):
        p,f,i=self.fixture();f['files']['lib/findlib.conf']['sha256']='0'*64
        with self.assertRaises(ValueError):toolchain.validate_definition(f,i)
    def test_expected_inventory_omission(self):
        p,f,i=self.fixture();del f['files']['lib/findlib.conf']
        with self.assertRaises(ValueError):toolchain.validate_definition(f,i)
    def test_expected_unknown_field(self):
        p,f,i=self.fixture();f['ok']=True
        with self.assertRaises(ValueError):toolchain.validate_definition(f,i)
    def test_expected_acceptance_type_coercion(self):
        p,f,i=self.fixture();f['proof_acceptance']=0
        with self.assertRaises(ValueError):toolchain.validate_definition(f,i)
    def test_expected_alias_chain_and_escape(self):
        p,f,i=self.fixture()
        for target in ('bin/tool','../outside','/absolute'):
            bad=copy.deepcopy(f);bad['files']['bin/tool']['canonical_relative']=target
            with self.assertRaises(ValueError):toolchain.validate_definition(bad,i)
    def test_expected_extra_empty_directory(self):
        p,f,i=self.fixture();f['directories'].append('lib/extra');f['directories'].sort()
        with self.assertRaises(ValueError):toolchain.validate_definition(f,i)
    def test_expected_duplicate_directory(self):
        p,f,i=self.fixture();f['directories']*=2
        with self.assertRaises(ValueError):toolchain.validate_definition(f,i)
    def test_current_wrong_bytes(self):
        p,f,i=self.fixture();(p/'lib/findlib.conf').write_text('changed')
        with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_missing_file(self):
        p,f,i=self.fixture();(p/'lib/findlib.conf').unlink()
        with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_extra_file_refused_before_payload_read(self):
        p,f,i=self.fixture();(p/'lib/unknown.cmi').write_text('extra')
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('payload read before membership refusal')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_extra_empty_directory(self):
        p,f,i=self.fixture();(p/'lib/extra').mkdir()
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('payload read before directory refusal')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_symlink_replaced_by_same_bytes_regular(self):
        p,f,i=self.fixture();(p/'bin/tool').unlink();(p/'bin/tool').write_bytes((p/'bin/tool.opt').read_bytes())
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('payload read before type refusal')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_regular_replaced_by_same_bytes_alias(self):
        p,f,i=self.fixture();(p/'lib/findlib.conf').unlink();(p/'lib/findlib.conf').symlink_to('../bin/tool.opt')
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('payload read before type refusal')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_alias_target_text_changed_same_target(self):
        p,f,i=self.fixture();(p/'bin/tool').unlink();(p/'bin/tool').symlink_to('./tool.opt')
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('payload read before alias text refusal')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_external_alias_refused_before_payload_read(self):
        p,f,i=self.fixture();outside=self.root/'outside';outside.write_text('fictional tool bytes')
        (p/'bin/tool').unlink();(p/'bin/tool').symlink_to(outside)
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('outside payload must not be read')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_directory_alias_refused_before_payload_read(self):
        p,f,i=self.fixture();(p/'lib/alias').symlink_to(p/'lib/pkg',target_is_directory=True)
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('directory alias payload read')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_root_alias_refused_before_payload_read(self):
        p,f,i=self.fixture();(p/'lib').rename(p/'otherlib');(p/'lib').symlink_to('otherlib',target_is_directory=True)
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('root alias payload read')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_current_fifo_refused_before_open(self):
        p,f,i=self.fixture();(p/'lib/findlib.conf').unlink();os.mkfifo(p/'lib/findlib.conf')
        with patch.object(Snapshot,'open_regular',side_effect=AssertionError('FIFO must not be opened')):
            with self.assertRaises(ValueError):toolchain.check_frame(Snapshot(),f)
    def test_late_payload_mutation_rejected(self):
        p,f,i=self.fixture();s=Snapshot();toolchain.check_frame(s,f);(p/'lib/findlib.conf').write_text('late')
        with self.assertRaises(ValueError):s.finish()
    def test_late_alias_replacement_rejected(self):
        p,f,i=self.fixture();s=Snapshot();toolchain.check_frame(s,f);(p/'bin/tool').unlink();(p/'bin/tool').symlink_to('tool.opt')
        with self.assertRaises(ValueError):s.finish()
    def test_late_empty_directory_rejected(self):
        p,f,i=self.fixture();s=Snapshot();toolchain.check_frame(s,f);(p/'lib/extra').mkdir()
        with self.assertRaises(ValueError):s.finish()
    def test_retained_provenance_only_loader(self):
        s=Snapshot();data=c.load_contract(s);frame,metadata=toolchain.load_definition(s,data);s.finish()
        self.assertEqual(len(frame['files']),9733);self.assertEqual(len(frame['directories']),202)
        self.assertTrue(all(str(c.CLOUD)in p for p in metadata))

def load_tests(loader, tests, pattern):
    # Shared fixtures use inheritance; run each concrete test body once.
    classes=(SnapshotTests,ParserTests,ReceiptTests,SourceTests,CompletedPipelineTests,
             StrictJSONTests,StrictReceiptTests,StrictCompletedPipelineTests,ToolchainFrameTests)
    return unittest.TestSuite(cls(name)for cls in classes for name in sorted(cls.__dict__)if name.startswith('test_'))


if __name__=='__main__':unittest.main()
