"""Pure selected validators and fictional fixtures; no collector main or scan."""
import ast
import copy
import datetime
import hashlib
import json
from pathlib import Path
import re
import types
import unittest

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-source-v7'
OLD=E/'persistent-string-promotion-final-absence-source-v6'
SOURCE=(H/'collector.py').read_bytes()
BASE=(OLD/'collector.py').read_bytes()

def pinned(path,sha):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==sha;return raw

def selected(raw,names,scope):
    nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names]
    assert {n.name for n in nodes}==set(names)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected-pure-source-only>','exec'),scope)
    return scope

builder={'ast':ast}
builder_raw=(H/'build-source.py').read_bytes()
for node in ast.parse(builder_raw).body:
    if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in ('CHANGES','LITERALS'):
        exec(compile(ast.Module(body=[node],type_ignores=[]),'<source-literals>','exec'),builder)
selected(builder_raw,['key','assignment','rewrite'],builder)

recovery=selected(pinned(E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685'),['need','exact','same','utc','ref','flags'],{'datetime':datetime,'Path':Path,'re':re})
legacy=selected(pinned(E/'launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'),['require','integer','validate_leader','leader_union','exact_leaders'],{'same_json':recovery['same']})
ns={'Path':Path,'json':json,'hashlib':hashlib,'C':C,'E':E}
literal_names={'SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','OUTER','OUTER_SHA','RECOVERY','RECOVERY_SHA','LEGACY','LEGACY_SHA','SOURCE_PINS','ABSENCE_SCHEMA','PREPARATION_FIELDS','ACTIVATION_FIELDS'}
for node in ast.parse(SOURCE).body:
    if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in literal_names:
        exec(compile(ast.Module(body=[node],type_ignores=[]),'<collector-literals-only>','exec'),ns)
selected(SOURCE,['need','reference','validate_prepared','validate_activation'],ns)
SESSIONS=[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]

def fixture():
    history={'schema':'fictional-thirteen-job-history','jobs':[{'session_id':session}for session in [None,*SESSIONS]],'proof_acceptance':False,'full_port_complete':False}
    raw=(json.dumps(history,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();sha=hashlib.sha256(raw).hexdigest()
    return {'schema':'persistent_string_promotion_v13_boundary_preparation_v1','history':history,'history_ref':{'path':str(ns['HISTORY']),'sha256':sha},'complete_input_refs':{str(ns['HISTORY']):sha},'leaders':[{'pid':10000+i,'pgrp':10000+i,'ppid':20000+i%68,'rss_bytes':0,'start_ticks':100+i,'state':'S'}for i in range(704)],'required_absent_pids':list(range(20000,20068)),'latest_history_utc':'2030-01-01T00:59:00+00:00','post_disposition_sessions':list(SESSIONS),'archive_representation':{'fictional':True},'historical_representation':{'fictional_opaque_metadata':True},'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}


class SourceConservationTests(unittest.TestCase):
    def test_exact_baseline_freeze_and_regeneration(self):
        self.assertEqual(hashlib.sha256(BASE).hexdigest(),'39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266')
        freeze=json.loads(pinned(OLD/'freeze.json','5729baf7237bd5752894f5e751c4ba22fd2291af87991c60bab12fe032ef0c30'))
        self.assertEqual(freeze['collector']['sha256'],hashlib.sha256(BASE).hexdigest())
        result,conservation=builder['rewrite'](BASE)
        self.assertEqual(result,SOURCE)
        self.assertEqual(len(conservation['changed_assignments']),7)
        self.assertEqual(len(conservation['exact_literal_changes']),4)
        self.assertEqual(len(conservation['unchanged_definitions']),9)

    def test_scan_activation_parser_chronology_and_caps_unchanged(self):
        def definitions(raw):return {n.name:ast.get_source_segment(raw.decode(),n)for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
        old,new=definitions(BASE),definitions(SOURCE)
        for name in old:
            if name!='validate_prepared':self.assertEqual(old[name],new[name],name)
        def assignments(raw):return {n.targets[0].id:ast.dump(n.value)for n in ast.parse(raw).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
        old,new=assignments(BASE),assignments(SOURCE)
        self.assertEqual({name for name in old if old[name]!=new[name]},set(builder['CHANGES']))
        self.assertEqual(ns['ABSENCE_SCHEMA'],'persistent_string_promotion_root_one_shot_absence_v7')

    def test_opaque_summary_has_no_operational_reader_or_claim(self):
        tree=ast.parse(SOURCE)
        self.assertFalse(any(isinstance(n,ast.Subscript)and isinstance(n.slice,ast.Constant)and n.slice.value=='historical_representation'for n in ast.walk(tree)))
        self.assertNotIn(b'validate_summary',SOURCE)
        self.assertNotIn(b'physical_sizes',SOURCE)
        self.assertIn(b"prepared_raw=checked(PREPARED,prepared_ref['sha256'])",SOURCE)
        self.assertIn(b"checked(PREPARED,prepared_ref['sha256'])==prepared_raw",SOURCE)
        self.assertIn(b"'actual_preparation_revalidated':False",SOURCE)
        self.assertEqual(len(ns['PREPARATION_FIELDS'].split()),15)

    def test_command_template_only_paths_hashes_and_final_null(self):
        new=json.loads((H/'command-template.json').read_bytes());old=json.loads((OLD/'command-template.json').read_bytes())
        argv=new['argv'];sha=hashlib.sha256(SOURCE).hexdigest()
        self.assertEqual(argv[:5],old['argv'][:5])
        self.assertEqual(argv[5:8],[str(H/'collector.py'),sha,sha])
        self.assertEqual([i for i,value in enumerate(argv)if value is None],[8])
        rewrite=[n for n in ast.parse(argv[4]).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Attribute)and isinstance(t.value,ast.Name)and t.value.id=='sys'and t.attr=='argv'for t in n.targets)]
        self.assertEqual(len(rewrite),1)
        fake=types.SimpleNamespace(argv=['-c',*argv[5:8],'a'*64])
        exec(compile(ast.Module(body=rewrite,type_ignores=[]),'<fictional-argument-routing>','exec'),{'sys':fake,'p':argv[5]})
        self.assertEqual(fake.argv,[argv[5],sha,'a'*64])
        for name in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):self.assertIs(new[name],False)

    def test_terminal_contract_only_expected_fields_paths_change(self):
        old=json.loads((OLD/'terminal-collection-contract.json').read_bytes());new=json.loads((H/'terminal-collection-contract.json').read_bytes())
        changed={key for key in old if old[key]!=new[key]}
        self.assertEqual(changed,{'collection_path','outcome_path','root_activation_path','preparation_result_field_count'})
        self.assertEqual(new['preparation_result_field_count'],15)
        self.assertEqual(new['terminal_exit_code_required'],0)
        self.assertIs(new['all_start_poll_terminal_returns_required'],True)

    def test_root_disposition_template_remains_inert(self):
        value=json.loads((H/'root-disposition-template.json').read_bytes())
        for key in ('actual_preparation_accepted','no_intervening_command_jobs','proof_acceptance','full_port_complete'):self.assertIs(value[key],False)
        self.assertIsNone(value['issued_utc'])
        self.assertIsNone(value['prepared_result']['sha256'])
        self.assertIsNone(value['root_source_review']['sha256'])
        self.assertEqual(value['prepared_result']['path'],str(ns['PREPARED']))


class PreparedMetadataTests(unittest.TestCase):
    def accept(self,value):return ns['validate_prepared'](value,{},recovery,legacy)
    def refuse(self,mutate):
        value=fixture();mutate(value)
        with self.assertRaises((ValueError,TypeError,KeyError,AssertionError)):self.accept(value)

    def test_fictional_complete_shape(self):
        value=fixture();leaders,pids=self.accept(value)
        self.assertIs(leaders,value['leaders']);self.assertIs(pids,value['required_absent_pids'])
        self.assertEqual(len(value['history']['jobs']),13)
        self.assertIsNone(value['history']['jobs'][0]['session_id'])
        self.assertNotIn(None,value['post_disposition_sessions'])

    def test_historical_representation_required_but_opaque(self):
        self.refuse(lambda value:value.pop('historical_representation'))
        for opaque in (None,False,0,'fictional',[1],{'fictional':True}):
            value=fixture();value['historical_representation']=opaque
            self.assertEqual(self.accept(value),(value['leaders'],value['required_absent_pids']))

    def test_summary_mutation_changes_whole_preparation_identity(self):
        value=fixture();before=json.dumps(value,sort_keys=True,separators=(',',':')).encode()
        value['historical_representation']['fictional_opaque_metadata']=False
        after=json.dumps(value,sort_keys=True,separators=(',',':')).encode()
        self.assertNotEqual(hashlib.sha256(before).digest(),hashlib.sha256(after).digest())

    def test_old_schema_sessions_and_extra_keys_refuse(self):
        self.refuse(lambda value:value.__setitem__('schema','persistent_string_promotion_v8_boundary_preparation_v1'))
        self.refuse(lambda value:value.__setitem__('post_disposition_sessions',[s for s in SESSIONS if s not in (48634,87576)]))
        self.refuse(lambda value:value['post_disposition_sessions'].reverse())
        self.refuse(lambda value:value['post_disposition_sessions'].insert(0,None))
        self.refuse(lambda value:value['post_disposition_sessions'].__setitem__(0,True))
        self.refuse(lambda value:value.__setitem__('extra',False))

    def test_leader_count_identity_and_uniqueness_refuse(self):
        self.refuse(lambda value:value['leaders'].pop())
        self.refuse(lambda value:value.__setitem__('leaders',value['leaders'][:585]))
        self.refuse(lambda value:value['leaders'].__setitem__(0,value['leaders'][1]))
        self.refuse(lambda value:value['leaders'][0].__setitem__('pgrp',9999))

    def test_control_count_type_and_uniqueness_refuse(self):
        self.refuse(lambda value:value['required_absent_pids'].pop())
        self.refuse(lambda value:value.__setitem__('required_absent_pids',value['required_absent_pids'][:59]))
        self.refuse(lambda value:value['required_absent_pids'].__setitem__(0,True))
        self.refuse(lambda value:value['required_absent_pids'].__setitem__(0,value['required_absent_pids'][1]))

    def test_history_bytes_path_and_map_binding_refuse(self):
        self.refuse(lambda value:value['history'].__setitem__('extra',True))
        self.refuse(lambda value:value['complete_input_refs'].clear())
        self.refuse(lambda value:value['history_ref'].__setitem__('path',str(E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json')))

    def test_all_authority_flags_refuse(self):
        for key in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
            self.refuse(lambda value,key=key:value.__setitem__(key,True))


class ActivationMetadataTests(unittest.TestCase):
    def setUp(self):
        self.now=datetime.datetime(2030,1,1,1,0,2,tzinfo=datetime.timezone.utc)
        self.source_sha=hashlib.sha256(SOURCE).hexdigest()
        review={'source_review_passed':True,'blocking_findings':[],'checked_files':{str(ns['SELF']):self.source_sha,**ns['SOURCE_PINS']},'proof_acceptance':False,'full_port_complete':False}
        self.review_raw=json.dumps(review).encode();self.review_sha=hashlib.sha256(self.review_raw).hexdigest()
        self.value={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':self.now.isoformat(),'source':ns['reference'](ns['SELF'],self.source_sha),'root_source_review':ns['reference'](ns['ROOT_REVIEW'],self.review_sha),'prepared_result':ns['reference'](ns['PREPARED'],hashlib.sha256(json.dumps(fixture()).encode()).hexdigest()),'actual_preparation_accepted':True,'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False}
    def reader(self,path,sha):
        assert str(path)==str(ns['ROOT_REVIEW'])and sha==self.review_sha
        return self.review_raw
    def validate(self,value):return ns['validate_activation'](value,self.source_sha,self.reader,json.loads,recovery,self.now)
    def test_fictional_root_accepted_sha_descriptor(self):self.assertEqual(self.validate(self.value),self.value['prepared_result'])
    def test_unaccepted_or_nonserial_preparation_refuses(self):
        for key in ('actual_preparation_accepted','no_intervening_command_jobs'):
            value=copy.deepcopy(self.value);value[key]=False
            with self.assertRaises(ValueError):self.validate(value)
    def test_freshness_bound_and_future_refuse(self):
        for stamp in ('2030-01-01T00:58:01+00:00','2030-01-01T01:00:03+00:00'):
            value=copy.deepcopy(self.value);value['issued_utc']=stamp
            with self.assertRaises(ValueError):self.validate(value)
    def test_wrong_review_preparation_and_source_binding_refuse(self):
        for field,key,replacement in [('prepared_result','path',str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json')),('root_source_review','path',str(C/'persistent-string-promotion-final-absence-root-source-review-v6.json')),('source','sha256','f'*64)]:
            value=copy.deepcopy(self.value);value[field][key]=replacement
            with self.assertRaises(ValueError):self.validate(value)


if __name__=='__main__':unittest.main()
