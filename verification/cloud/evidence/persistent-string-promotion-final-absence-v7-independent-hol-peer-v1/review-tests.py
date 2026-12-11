"""Independent finite source review and pure fictional metadata tests only.

The collector module, main, loader, scanner and provider are never executed.
Only explicitly selected pure validation functions are compiled in memory.
"""
import ast
import copy
import datetime
import hashlib
import json
from pathlib import Path
import re
import unittest

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
AUTHOR=E/'persistent-string-promotion-final-absence-source-v7'
BASE=E/'persistent-string-promotion-final-absence-source-v6'
HIST=E/'persistent-string-promotion-generation7-completed-history-prefix-v1'
REVIEW=E/'persistent-string-promotion-generation7-completed-history-prefix-independent-v1/review.json'
SUMMARY=E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py'
CHECKED={};SIZES={}

def read(path,sha=None):
    path=Path(path)
    assert path.is_relative_to(C)and path.suffix in ('.py','.json','.md','.diff','.txt')
    assert path.resolve(strict=True)==path and path.stat().st_size<=16*2**20
    raw=path.read_bytes();found=hashlib.sha256(raw).hexdigest()
    assert sha is None or found==sha,(path,sha,found)
    assert str(path)not in CHECKED or CHECKED[str(path)]==found
    CHECKED[str(path)]=found;SIZES[str(path)]=len(raw);return raw

manifest=json.loads(read(AUTHOR/'manifest.json','a657ec62fa7250a3200b0ebba1e53da28693040727e0ca265d260dde7349bd08'))
freeze=json.loads(read(AUTHOR/'freeze.json','18d5e302a837173219618b2f3b57428ff947b84d7e1cb5c5296584a3f27f2b66'))
for path,sha in manifest['files'].items():read(path,sha)
old=read(BASE/'collector.py','39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266').decode()
new=read(AUTHOR/'collector.py','4a0eac1e2c6fd5dac4d99bbe8aa7527a715613040bc60fc6a21f3d93485520c6').decode()
history=json.loads(read(HIST/'history.json','ca3a3e78aeed9f9671a38960ca34c1e8c4f5455c1eb7a43d1dfe0dde36fc32e5'))
vectors=json.loads(read(HIST/'vectors.json','4bd2207bab32d35e28e47b6a5f96233cf98148705deeaf7a2a6f6fb4d7055525'))
review=json.loads(read(REVIEW,'9b1a2ed6aade500ad5a46aa82bfe1a371df6b1fb1f3dae68f9196ecc60d2240c'))
summary_raw=read(SUMMARY,'016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277')

def defs(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assigns(text):return {n.targets[0].id:n for n in ast.parse(text).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def pure(raw,names,ns):
    nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names]
    assert {n.name for n in nodes}==set(names)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<peer-selected-pure-validators>','exec'),ns)
    return ns

recovery=pure(read(E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685'),['need','exact','utc','same','ref','flags'],{'datetime':datetime,'Path':Path,'re':re})
legacy=pure(read(E/'launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'),['require','integer','validate_leader','leader_union','exact_leaders'],{'same_json':recovery['same']})
constants={'C':C,'E':E,'Path':Path,'json':json,'hashlib':hashlib}
selected_constants={'SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','PREPARATION_FIELDS','ACTIVATION_FIELDS','OUTER','OUTER_SHA','RECOVERY','RECOVERY_SHA','LEGACY','LEGACY_SHA','SOURCE_PINS','ABSENCE_SCHEMA'}
for node in ast.parse(new).body:
    if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in selected_constants:
        exec(compile(ast.Module(body=[node],type_ignores=[]),'<peer-source-literals-only>','exec'),constants)
pure(new,['need','reference','validate_prepared','validate_activation'],constants)
SESSIONS=[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]

def specimen():
    # These PIDs, timestamps, history contents and summary are fictional.
    h={'fictional_only':True,'jobs':[{'session_id':sid}for sid in [None,*SESSIONS]]}
    raw=(json.dumps(h,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();sha=hashlib.sha256(raw).hexdigest()
    result={name:False for name in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete')}
    result.update(schema='persistent_string_promotion_v13_boundary_preparation_v1',history=h,history_ref={'path':str(constants['HISTORY']),'sha256':sha},complete_input_refs={str(constants['HISTORY']):sha},leaders=[{'pid':700000+i,'pgrp':700000+i,'ppid':800000+i%68,'start_ticks':900000+i,'rss_bytes':0,'state':'S'}for i in range(704)],required_absent_pids=list(range(800000,800068)),latest_history_utc='2040-01-02T00:00:00+00:00',post_disposition_sessions=list(SESSIONS),archive_representation={'fictional':True},historical_representation={'fictional':True,'untrusted_accounting_claim':-17})
    return result

class Conservation(unittest.TestCase):
    def test_frozen_manifest_complete_finite_hashes_and_sizes(self):
        self.assertEqual(len(manifest['files']),34)
        self.assertEqual(set(manifest['files']),set(manifest['file_bytes']))
        self.assertEqual(sum(manifest['file_bytes'].values()),860097)
        for path,size in manifest['file_bytes'].items():self.assertEqual(SIZES[path],size)
        self.assertEqual(freeze['manifest']['sha256'],CHECKED[str(AUTHOR/'manifest.json')])
        baseline=json.loads(read(BASE/'freeze.json'))
        self.assertEqual(baseline['collector']['sha256'],CHECKED[str(BASE/'collector.py')])
        self.assertEqual(baseline['manifest']['sha256'],CHECKED[str(BASE/'manifest.json')])

    def test_independent_whole_source_literal_reconstruction(self):
        changes={
         "SELF=E/'persistent-string-promotion-final-absence-source-v6/collector.py'":"SELF=E/'persistent-string-promotion-final-absence-source-v7/collector.py'",
         "OUT=E/'persistent-string-promotion-final-absence-v7'":"OUT=E/'persistent-string-promotion-final-absence-v8'",
         "ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v7.json'":"ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v8.json'",
         "ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v6.json'":"ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v7.json'",
         "PREPARED=E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'":"PREPARED=E/'persistent-string-promotion-boundary-bindings-v10/preparation-result.json'",
         "HISTORY=E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json'":"HISTORY=E/'persistent-string-promotion-boundary-bindings-v10/post-disposition-history.json'",
         'post_disposition_sessions archive_representation physical_identity_or_current_absence_observed':'post_disposition_sessions archive_representation historical_representation physical_identity_or_current_absence_observed',
         "value['schema']=='persistent_string_promotion_v8_boundary_preparation_v1'":"value['schema']=='persistent_string_promotion_v13_boundary_preparation_v1'",
         '[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]':'[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]',
         'len(leaders)==585':'len(leaders)==704','len(pids)==59':'len(pids)==68'}
        candidate=old
        for before,after in changes.items():
            self.assertEqual(candidate.count(before),1,before);candidate=candidate.replace(before,after)
        self.assertEqual(candidate,new)

    def test_nine_functions_and_all_other_assignments_unchanged(self):
        a,b=defs(old),defs(new);self.assertEqual(set(a),set(b))
        self.assertEqual([name for name in a if a[name]!=b[name]],['validate_prepared'])
        self.assertEqual(len(a)-1,9)
        a,b=assigns(old),assigns(new)
        self.assertEqual({name for name in a if ast.dump(a[name])!=ast.dump(b[name])},{'SELF','OUT','ACTIVATION','ROOT_REVIEW','PREPARED','HISTORY','PREPARATION_FIELDS'})

    def test_root_authentication_and_chronology_remain_byte_identical(self):
        body=defs(new)
        for name in ('validate_activation','main','load_sources','scan_and_validate','save'):
            self.assertEqual(body[name],defs(old)[name])
        self.assertIn("0<=(now-recovery['utc'](value['issued_utc'])).total_seconds()<=120",body['validate_activation'])
        self.assertIn("checked(PREPARED,prepared_ref['sha256'])==prepared_raw",body['main'])
        self.assertEqual(body['main'].count('validate_activation('),2)
        self.assertIn('OUT.mkdir(exist_ok=False)',body['main'])
        self.assertIn("'actual_preparation_revalidated':False",body['main'])

    def test_raw_scan_and_parser_conservation_without_execution(self):
        text=defs(new)['scan_and_validate']
        self.assertLess(text.index('record_raw(raw)'),text.index("recovery['exact'](raw"))
        self.assertIn('record_raw(error.report)',text)
        self.assertIn("set(row)=={'pid','pgrp','start_ticks','state','raw_stat'}",text)
        self.assertIn("h['parse_fresh_proc_stat'](str(row['pid']),row['raw_stat'])",text)
        self.assertIn("recovery['same'](parsed,row)",text)
        self.assertIn("row['pid']not in pids",text)
        self.assertIn("recovery['utc'](prepared['latest_history_utc']),now(),legacy,ABSENCE_SCHEMA",text)

    def test_opaque_field_not_used_as_any_summary_authority(self):
        tree=ast.parse(new)
        self.assertEqual(new.count('historical_representation'),1)
        self.assertFalse(any(isinstance(n,ast.Subscript)and isinstance(n.slice,ast.Constant)and n.slice.value=='historical_representation'for n in ast.walk(tree)))
        self.assertNotIn('validate_summary',new);self.assertNotIn('physical_sizes',new)
        api=next(n for n in ast.parse(summary_raw).body if isinstance(n,ast.FunctionDef)and n.name=='validate_summary')
        self.assertIn('physical_sizes',[n.arg for n in api.args.kwonlyargs])
        self.assertIn('physical_pins',[n.arg for n in api.args.kwonlyargs])
        self.assertEqual(constants['ABSENCE_SCHEMA'],'persistent_string_promotion_root_one_shot_absence_v7')

    def test_complete_command_loader_unchanged(self):
        a=json.loads(read(BASE/'command-template.json'));b=json.loads(read(AUTHOR/'command-template.json'))
        self.assertEqual(a['argv'][:5],b['argv'][:5])
        sha=CHECKED[str(AUTHOR/'collector.py')]
        self.assertEqual(b['argv'][5:],[str(AUTHOR/'collector.py'),sha,sha,None])
        self.assertEqual({key for key in a if a[key]!=b[key]},{'argv','root_disposition_path'})
        for flag in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):self.assertIs(b[flag],False)

    def test_terminal_and_disposition_templates_remain_held(self):
        a=json.loads(read(BASE/'terminal-collection-contract.json'));b=json.loads(read(AUTHOR/'terminal-collection-contract.json'))
        self.assertEqual({key for key in a if a[key]!=b[key]},{'collection_path','outcome_path','root_activation_path','preparation_result_field_count'})
        self.assertEqual(b['preparation_result_field_count'],15)
        self.assertEqual(b['terminal_exit_code_required'],0)
        self.assertIs(b['all_start_poll_terminal_returns_required'],True)
        value=json.loads(read(AUTHOR/'root-disposition-template.json'))
        for flag in ('actual_preparation_accepted','no_intervening_command_jobs','proof_acceptance','full_port_complete'):self.assertIs(value[flag],False)
        for field in ('prepared_result','root_source_review'):self.assertIsNone(value[field]['sha256'])

class FrozenHistory(unittest.TestCase):
    def test_thirteen_jobs_twelve_positive_sessions_and_one_null(self):
        sessions=[row['session_id']for row in history['jobs']]
        self.assertEqual(len(sessions),13);self.assertEqual(sessions.count(None),1)
        self.assertEqual(sorted(s for s in sessions if s is not None),SESSIONS)
        self.assertEqual(sessions,review['included_sessions'])
        self.assertEqual(sessions[-2:],[48634,87576])
    def test_frozen_vectors_count_shape_and_uniqueness(self):
        leaders,pids=vectors['leaders'],vectors['required_absent_pids']
        self.assertEqual(len(leaders),704);self.assertEqual(len(pids),68)
        legacy['exact_leaders'](leaders,leaders)
        self.assertEqual(len({row['pgrp']for row in leaders}),704)
        self.assertEqual(pids,sorted(set(pids)));self.assertTrue(all(type(p)is int and p>0 for p in pids))
        self.assertEqual(pids,history['all_known_control_pids'])
        self.assertEqual(vectors['counts']['earlier_baseline_leaders_outside_listed_jobs']+vectors['counts']['listed_job_receipts'],704)
    def test_frozen_review_refs_and_false_current_authority(self):
        self.assertEqual(review['history'],vectors['history'])
        for field,path in [('history',HIST/'history.json'),('vectors',HIST/'vectors.json')]:
            self.assertEqual(review[field],{'path':str(path),'sha256':CHECKED[str(path)]})
        self.assertEqual(review['leader_count'],704);self.assertEqual(review['control_count'],68)
        self.assertIs(review['source_metadata_review_passed'],True);self.assertEqual(review['blocking_findings'],[])
        self.assertIs(review['thirteen_completed_jobs_internally_complete'],True)
        for flag in ('current_absence_observed','runtime_validation_performed','execution_authorization','proof_acceptance','full_port_complete'):self.assertIs(review[flag],False)
        self.assertIs(history['all_jobs_since_disposition_listed'],False)

class PurePrepared(unittest.TestCase):
    def call(self,value):return constants['validate_prepared'](value,{},recovery,legacy)
    def reject(self,edit):
        value=specimen();edit(value)
        with self.assertRaises((ValueError,KeyError,TypeError,AssertionError)):self.call(value)
    def test_fictional_vector_accepts_without_summary_semantics(self):
        value=specimen();self.assertEqual(self.call(value),(value['leaders'],value['required_absent_pids']))
    def test_opaque_json_variants_cannot_change_returned_authority(self):
        for opaque in (None,False,19,'fictional',[1,2],{'accounting':{'made_up_count':-1},'proof_acceptance':True}):
            value=specimen();value['historical_representation']=opaque
            leaders,pids=self.call(value)
            self.assertIs(leaders,value['leaders']);self.assertIs(pids,value['required_absent_pids'])
    def test_summary_presence_and_digest_binding(self):
        self.reject(lambda value:value.pop('historical_representation'))
        value=specimen();a=json.dumps(value,sort_keys=True).encode();value['historical_representation']={'different':True};b=json.dumps(value,sort_keys=True).encode()
        self.assertNotEqual(hashlib.sha256(a).digest(),hashlib.sha256(b).digest())
    def test_old_schema_and_sessions_refuse(self):
        self.reject(lambda v:v.__setitem__('schema','persistent_string_promotion_v8_boundary_preparation_v1'))
        self.reject(lambda v:v.__setitem__('post_disposition_sessions',[s for s in SESSIONS if s not in (48634,87576)]))
        self.reject(lambda v:v['post_disposition_sessions'].reverse())
        self.reject(lambda v:v['post_disposition_sessions'].insert(0,None))
        self.reject(lambda v:v['post_disposition_sessions'].__setitem__(0,True))
    def test_leader_incomplete_or_identity_change_refuses(self):
        self.reject(lambda v:v['leaders'].pop())
        self.reject(lambda v:v['leaders'].__setitem__(0,v['leaders'][1]))
        self.reject(lambda v:v['leaders'][0].__setitem__('pid',True))
        self.reject(lambda v:v['leaders'][0].__setitem__('pgrp',123))
    def test_controls_incomplete_duplicate_or_boolean_refuse(self):
        self.reject(lambda v:v['required_absent_pids'].pop())
        self.reject(lambda v:v['required_absent_pids'].__setitem__(0,v['required_absent_pids'][1]))
        self.reject(lambda v:v['required_absent_pids'].__setitem__(0,True))
    def test_history_path_bytes_map_and_timestamp_refuse(self):
        self.reject(lambda v:v['history'].__setitem__('mutated',True))
        self.reject(lambda v:v['complete_input_refs'].clear())
        self.reject(lambda v:v['history_ref'].__setitem__('path','/fictional/other-history.json'))
        self.reject(lambda v:v.__setitem__('latest_history_utc','2040-01-02T01:00:00+01:00'))
    def test_extra_field_and_top_level_authority_refuse(self):
        self.reject(lambda v:v.__setitem__('unreviewed',True))
        for field in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
            self.reject(lambda v,field=field:v.__setitem__(field,True))

class PureActivation(unittest.TestCase):
    def setUp(self):
        self.now=datetime.datetime(2040,1,2,0,1,0,tzinfo=datetime.timezone.utc)
        self.sha=CHECKED[str(AUTHOR/'collector.py')]
        self.review={'source_review_passed':True,'blocking_findings':[],'checked_files':{str(constants['SELF']):self.sha,**constants['SOURCE_PINS']},'proof_acceptance':False,'full_port_complete':False}
        self.value={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':self.now.isoformat(),'source':{'path':str(constants['SELF']),'sha256':self.sha},'root_source_review':{'path':str(constants['ROOT_REVIEW']),'sha256':'b'*64},'prepared_result':{'path':str(constants['PREPARED']),'sha256':'c'*64},'actual_preparation_accepted':True,'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False}
    def call(self,value):
        def read_review(path,sha):
            assert str(path)==str(constants['ROOT_REVIEW'])and sha=='b'*64
            return json.dumps(self.review).encode()
        return constants['validate_activation'](value,self.sha,read_review,json.loads,recovery,self.now)
    def test_fictional_activation_and_inclusive_120_second_bound(self):
        self.assertEqual(self.call(self.value),self.value['prepared_result'])
        self.value['issued_utc']=(self.now-datetime.timedelta(seconds=120)).isoformat()
        self.assertEqual(self.call(self.value),self.value['prepared_result'])
    def test_stale_and_future_root_activation_refuse(self):
        for offset in (-121,1):
            value=copy.deepcopy(self.value);value['issued_utc']=(self.now+datetime.timedelta(seconds=offset)).isoformat()
            with self.assertRaises(ValueError):self.call(value)
    def test_preparation_unaccepted_and_intervening_jobs_refuse(self):
        for field in ('actual_preparation_accepted','no_intervening_command_jobs'):
            value=copy.deepcopy(self.value);value[field]=False
            with self.assertRaises(ValueError):self.call(value)
    def test_review_blocker_missing_pin_and_authority_refuse(self):
        original=copy.deepcopy(self.review)
        edits=[lambda r:r.__setitem__('source_review_passed',False),lambda r:r.__setitem__('blocking_findings',['fixture blocker']),lambda r:r['checked_files'].pop(next(iter(constants['SOURCE_PINS']))),lambda r:r.__setitem__('proof_acceptance',True)]
        for edit in edits:
            self.review=copy.deepcopy(original);edit(self.review)
            with self.assertRaises(ValueError):self.call(self.value)
    def test_fixed_source_review_and_prepared_paths_and_digest_shape_refuse(self):
        for field,key,bad in [('source','sha256','f'*64),('root_source_review','path','/fictional/other-review.json'),('prepared_result','path','/fictional/other-preparation.json'),('prepared_result','sha256','not-a-digest')]:
            value=copy.deepcopy(self.value);value[field][key]=bad
            with self.assertRaises(ValueError):self.call(value)

if __name__=='__main__':unittest.main()
