"""AUTHOR tests: tiny FICTIONAL censuses and summaries, never provider evidence.

Only pinned source/metadata is read. The production metadata fragment is executed
as pure function definitions. No consumer main, preparation, provider, physical
payload, process scan, archive, operational acceptance or candidate write runs.
Private-policy adapters below exist only in this fictional test namespace.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path
import unittest

E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
H=E/'persistent-string-promotion-v13-core-metadata-consumer-fixtures-v1'
PARENT=E/'persistent-string-promotion-v13-post-acceptance-source-v1'
SOURCE_PATH=E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py'
POLICY_PATH=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'
SOURCE_SHA='016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277'
POLICY_SHA='de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'
HELPER_SHA='784a426b80e929e9554fbf0cc4827f6732cc8326332ad5e47675132a45fa6b9d'
BUILDER_SHA='2399b15ddcddd9afe74caa395455e385e4dab62f2d9d9b6612b39218eb86ebd1'


def sha(raw):return hashlib.sha256(raw).hexdigest()
def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
def pinned(path,digest):
    raw=path.read_bytes();assert sha(raw)==digest;return raw


SOURCE_RAW=pinned(SOURCE_PATH,SOURCE_SHA)
POLICY_RAW=pinned(POLICY_PATH,POLICY_SHA)
HELPER_RAW=pinned(PARENT/'metadata_summary.py',HELPER_SHA)
BUILDER_RAW=pinned(PARENT/'build.py',BUILDER_SHA)
CONTRACT={'__name__':'_fictional_policy_helper_test'}
exec(compile(SOURCE_RAW,'<exact-pure-summary-contract>','exec'),CONTRACT)


def helper_namespace():
    namespace={'hashlib':hashlib,
        'HISTORICAL_SUMMARY_SOURCE':{'path':str(SOURCE_PATH),'sha256':SOURCE_SHA},
        'HISTORICAL_SUMMARY_POLICY':{'path':str(POLICY_PATH),'sha256':POLICY_SHA}}
    exec(compile(HELPER_RAW,'<exact-pure-metadata-fragment>','exec'),namespace)
    return namespace


# Every path and physical fact below is explicitly FICTIONAL. These witnesses
# exercise only the unchanged private-policy algebra, never fixed-policy admission.
BASE='/fictional/base';SECOND='/fictional/second';HISTORY='/fictional/history.json';EXTRA='/fictional/later-control'
FAKE_SHA='f'*64
POLICY={
    'required_physical_base':{BASE:'1'*64},
    'G7':{'selected_logical_obligations':{'/fictional/member':{'sha256':'3'*64}},'map_contexts':{}},
    'whole_representations':{'/fictional/whole-a':{'whole':{'sha256':'4'*64}},'/fictional/whole-b':{'whole':{'sha256':'5'*64}}},
    'whole_map_contexts':{},
    'fixed_post_replay':{'expected_result_canonical_sha256':'6'*64},
}
for i in range(7):
    POLICY['G7']['map_contexts']['fictional-map-'+str(i)]={
        'source_record':{'path':'/fictional/map-source-'+str(i),'sha256':'7'*64},
        'logical_map_canonical_sha256':str(i+1)*64,
        'selected_paths':[]if i in(2,6)else['/fictional/member']}
for tag,whole,phases in (
    ('fictional-helper-whole','/fictional/whole-a',['materializer.prepare','materializer.validate','guard.validate']),
    ('fictional-mat-whole','/fictional/whole-b',['materializer.prepare'])):
    POLICY['whole_map_contexts'][tag]={'source_record':{'path':'/fictional/whole-source-'+tag,'sha256':'8'*64},'logical_map_canonical_sha256':'9'*64,'required_phases':phases,'represented_refs':{whole:POLICY['whole_representations'][whole]['whole']['sha256']}}


def witness(mode,pins,sizes):
    phases={}
    selected=POLICY['G7']['selected_logical_obligations']
    phase_names={'prepare-only':['materializer.prepare'],'prepare+validate':['materializer.prepare','materializer.validate'],'guard-only':['guard.validate']}[mode]
    for phase in phase_names:
        maps={};wholes={}
        for whole,specs,target in ((False,POLICY['G7']['map_contexts'],maps),(True,POLICY['whole_map_contexts'],wholes)):
            for tag,spec in sorted(specs.items()):
                if whole and phase not in spec['required_phases']:continue
                represented=spec['represented_refs']if whole else{p:selected[p]['sha256']for p in spec['selected_paths']}
                target[tag]={'schema':'promotion_v13_historical_whole_map_coverage_v1'if whole else'promotion_v13_historical_map_coverage_v1','policy_sha256':FAKE_SHA,'operation_tag':tag,'source_record':dict(spec['source_record']),'logical_map_sha256':spec['logical_map_canonical_sha256'],'represented_pairs_sha256':sha(canonical(represented)),'represented_count':len(represented),'complete_represented_coverage':True,'proof_acceptance':False,'full_port_complete':False}
        phases[phase]={'maps':maps,'whole_maps':wholes,'whole_refs':{p:spec['whole']['sha256']for p,spec in POLICY['whole_representations'].items()},'post_result_sha256':'6'*64,'completed':True}
    total=sum(sizes.values())
    return {'schema':'promotion_v13_historical_representation_summary_v1','policy_sha256':FAKE_SHA,'g7_archive_verified':True,'phases':phases,'current_filesystem_identity':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False,'accounting':{'schema':'promotion_v13_shared_operation_budget_accounting_v1','physical_file_count':len(pins),'physical_bytes':total,'index_reserved_bytes':16777216,'operation_work_reserved_bytes':0,'derived_whole_reserved_bytes':0,'charged_bytes':total+16777216,'retained_metadata_export_count':2*len(phase_names),'retained_accounting_export_count':len(phase_names),'poisoned':False,'active_operation':None,'active_scope':None,'active_phase':None,'completed_phases':sorted(phase_names),'current_filesystem_identity_claimed':False,'proof_acceptance':False,'full_port_complete':False}}


def inventory(pins,sizes):
    return {path:{'path':path,'expected_sha256':digest,'identity':{'size':sizes[path]}}for path,digest in pins.items()}


def fiction():
    namespace=helper_namespace();calls=[]
    def private_fixture_validator(summary,*,policy_raw,phase_mode,physical_pins,physical_sizes):
        assert policy_raw==b'FICTIONAL-POLICY-NOT-OPERATIONAL'
        calls.append((phase_mode,dict(physical_pins),dict(physical_sizes)))
        count,total=CONTRACT['_physical_census'](POLICY,physical_pins,physical_sizes)
        return CONTRACT['_validate'](summary,POLICY,FAKE_SHA,phase_mode,count,total)
    # Test-only adapter; production source is separately checked to call only the
    # fixed public validate_summary API after authenticated metadata loading.
    namespace['load_metadata_summary']=lambda read_raw,pins:({'validate_summary':private_fixture_validator},b'FICTIONAL-POLICY-NOT-OPERATIONAL')
    pins={BASE:'1'*64,SECOND:'2'*64};sizes={BASE:13,SECOND:7}
    history_raw=b'{"fictional_history":true}\n';history_ref={'path':HISTORY,'sha256':sha(history_raw)}
    original_pins={**pins,HISTORY:history_ref['sha256']};original_sizes={**sizes,HISTORY:len(history_raw)}
    original={'schema':'persistent_string_promotion_v13_boundary_preparation_v1','history_ref':history_ref,'complete_input_refs':original_pins,'historical_representation':witness('prepare-only',original_pins,original_sizes)}
    all_pins={**original_pins,EXTRA:'a'*64};all_sizes={**original_sizes,EXTRA:11}
    materialized={'checked_boundary':{'historical_representation':witness('prepare+validate',all_pins,all_sizes)}}
    return namespace,calls,pins,sizes,history_raw,original,all_pins,all_sizes,materialized


class FixedMetadataLoaderTests(unittest.TestCase):
    def setUp(self):
        self.ns=helper_namespace();self.pins={str(SOURCE_PATH):SOURCE_SHA,str(POLICY_PATH):POLICY_SHA}
        self.raw={str(SOURCE_PATH):SOURCE_RAW,str(POLICY_PATH):POLICY_RAW};self.reads=[]
    def read(self,value):self.reads.append(value['path']);return self.raw[value['path']]
    def test_exact_loader_reads_only_two_metadata_sources(self):
        namespace,policy=self.ns['load_metadata_summary'](self.read,self.pins)
        self.assertEqual(self.reads,[str(SOURCE_PATH),str(POLICY_PATH)])
        self.assertIs(policy,POLICY_RAW)
        self.assertEqual(namespace['POLICY_SHA256'],POLICY_SHA)
        self.assertTrue(callable(namespace['validate_summary']))
    def test_missing_source_pin_refuses_before_read(self):
        self.pins.pop(str(SOURCE_PATH))
        with self.assertRaises(ValueError):self.ns['load_metadata_summary'](self.read,self.pins)
        self.assertFalse(self.reads)
    def test_missing_policy_pin_refuses(self):
        self.pins.pop(str(POLICY_PATH))
        with self.assertRaises(ValueError):self.ns['load_metadata_summary'](self.read,self.pins)
    def test_changed_source_bytes_refuse(self):
        self.raw[str(SOURCE_PATH)]=SOURCE_RAW+b'\n'
        with self.assertRaises(ValueError):self.ns['load_metadata_summary'](self.read,self.pins)
    def test_changed_policy_bytes_refuse(self):
        self.raw[str(POLICY_PATH)]=POLICY_RAW+b'\n'
        with self.assertRaises(ValueError):self.ns['load_metadata_summary'](self.read,self.pins)
    def test_nonbytes_source_refuses(self):
        self.raw[str(SOURCE_PATH)]=bytearray(SOURCE_RAW)
        with self.assertRaises(ValueError):self.ns['load_metadata_summary'](self.read,self.pins)
    def test_operational_fragment_uses_only_public_summary_entrypoint(self):
        tree=ast.parse(HELPER_RAW)
        summaries=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Subscript)and isinstance(n.func.slice,ast.Constant)]
        self.assertEqual([n.func.slice.value for n in summaries],['validate_summary']*3)
        self.assertNotIn(b'_validate(',HELPER_RAW)
        self.assertNotIn(b'_physical_census(',HELPER_RAW)


class CensusAndWitnessTests(unittest.TestCase):
    def setUp(self):
        (self.ns,self.calls,self.pins,self.sizes,self.history_raw,self.original,self.all_pins,self.all_sizes,self.materialized)=fiction()
    def prepare(self):
        self.ns['validate_initial_preparation_summary'](self.original,self.pins,inventory(self.pins,self.sizes),self.history_raw,None)
    def writer(self,rows=None):
        return self.ns['validate_writer_summary_metadata'](self.original,{'input_refs':self.pins},self.materialized,self.all_pins,inventory(self.all_pins,self.all_sizes)if rows is None else rows,None)
    def test_initial_provider_includes_history_not_two_pass_census(self):
        before=(len(self.pins),sum(self.sizes.values()));self.prepare()
        mode,pins,sizes=self.calls[-1]
        self.assertEqual(mode,'prepare-only');self.assertEqual(before,(2,20))
        self.assertEqual((len(pins),sum(sizes.values())),(3,20+len(self.history_raw)))
        self.assertEqual(sizes[HISTORY],len(self.history_raw))
    def test_writer_uses_original_subset_then_complete_map(self):
        result=self.writer();self.assertIs(result,self.materialized['checked_boundary']['historical_representation'])
        self.assertEqual([row[0]for row in self.calls],['prepare-only','prepare+validate'])
        self.assertEqual(self.calls[0][1],self.original['complete_input_refs']);self.assertEqual(self.calls[1][1],self.all_pins)
        self.assertEqual(self.calls[1][2][EXTRA],11)
        self.assertNotIn(EXTRA,self.calls[0][2])
    def test_initial_history_already_physical_refuses(self):
        self.pins[HISTORY]=sha(self.history_raw);self.sizes[HISTORY]=len(self.history_raw)
        with self.assertRaises(ValueError):self.prepare()
    def test_history_raw_digest_mismatch_refuses(self):
        self.history_raw+=b'changed'
        with self.assertRaises(ValueError):self.prepare()
    def test_original_complete_map_extra_unknown_path_refuses(self):
        self.original['complete_input_refs']['/fictional/unseen']='b'*64
        with self.assertRaises(ValueError):self.prepare()
    def test_initial_wrong_schema_refuses(self):
        self.original['schema']='persistent_string_promotion_v8_boundary_preparation_v1'
        with self.assertRaises(ValueError):self.prepare()
    def test_writer_wrong_schema_refuses(self):
        self.original['schema']='unknown'
        with self.assertRaises(ValueError):self.writer()
    def test_wrong_original_subset_hash_refuses(self):
        self.all_pins[BASE]='b'*64
        with self.assertRaises(ValueError):self.writer()
    def test_wrong_inventory_path_refuses(self):
        rows=inventory(self.all_pins,self.all_sizes);rows[BASE]['path']='/fictional/substitution'
        with self.assertRaises(ValueError):self.writer(rows)
    def test_wrong_inventory_hash_refuses(self):
        rows=inventory(self.all_pins,self.all_sizes);rows[BASE]['expected_sha256']='b'*64
        with self.assertRaises(ValueError):self.writer(rows)
    def test_bool_size_refuses(self):
        rows=inventory(self.all_pins,self.all_sizes);rows[BASE]['identity']['size']=True
        with self.assertRaises(ValueError):self.writer(rows)
    def test_inventory_domain_omission_refuses(self):
        rows=inventory(self.all_pins,self.all_sizes);rows.pop(EXTRA)
        with self.assertRaises(ValueError):self.writer(rows)
    def test_wrong_original_size_mismatches_accounting(self):
        rows=inventory(self.all_pins,self.all_sizes);rows[BASE]['identity']['size']+=1
        with self.assertRaises(ValueError):self.writer(rows)
    def test_wrong_expanded_only_size_mismatches_final_accounting(self):
        rows=inventory(self.all_pins,self.all_sizes);rows[EXTRA]['identity']['size']+=1
        with self.assertRaises(ValueError):self.writer(rows)
    def test_wrong_initial_accounting_count_refuses(self):
        self.original['historical_representation']['accounting']['physical_file_count']=2
        with self.assertRaises(ValueError):self.prepare()
    def test_wrong_initial_accounting_total_refuses(self):
        self.original['historical_representation']['accounting']['physical_bytes']=20
        with self.assertRaises(ValueError):self.prepare()
    def test_malformed_logical_witness_refuses(self):
        self.original['historical_representation']['phases']['materializer.prepare']['maps']['fictional-map-0']['represented_pairs_sha256']='a'*64
        with self.assertRaises(ValueError):self.prepare()
    def test_unknown_summary_field_refuses(self):
        self.original['historical_representation']['unknown']=False
        with self.assertRaises(ValueError):self.prepare()
    def test_unknown_accounting_field_refuses(self):
        self.materialized['checked_boundary']['historical_representation']['accounting']['unknown']=False
        with self.assertRaises(ValueError):self.writer()
    def test_unknown_logical_field_refuses(self):
        self.materialized['checked_boundary']['historical_representation']['phases']['materializer.validate']['unknown']=False
        with self.assertRaises(ValueError):self.writer()
    def test_final_prepare_only_instead_of_prepare_validate_refuses(self):
        self.materialized['checked_boundary']['historical_representation']=witness('prepare-only',self.all_pins,self.all_sizes)
        with self.assertRaises(ValueError):self.writer()
    def test_original_prepare_validate_instead_of_prepare_only_refuses(self):
        self.original['historical_representation']=witness('prepare+validate',self.original['complete_input_refs'],{**self.sizes,HISTORY:len(self.history_raw)})
        with self.assertRaises(ValueError):self.writer()
    def test_final_active_operation_or_extra_export_refuses(self):
        value=self.materialized['checked_boundary']['historical_representation']['accounting']
        for field,bad in [('active_operation','fictional-active'),('retained_metadata_export_count',5),('retained_accounting_export_count',3)]:
            with self.subTest(field=field):
                old=value[field];value[field]=bad
                with self.assertRaises(ValueError):self.writer()
                value[field]=old


def strengthened_blocks():
    candidates=[node.value.value for node in ast.walk(ast.parse(BUILDER_RAW))if isinstance(node,ast.Assign)and any(isinstance(target,ast.Name)and target.id=='after'for target in node.targets)and isinstance(node.value,ast.Constant)and type(node.value.value)is str]
    inventory_block=next(text for text in candidates if text.startswith("inventory_ref=outcome['files']['inventory']"))
    history_block=next(text for text in candidates if text.startswith("prepared_ref=outcome['files']['preparation_result']"))
    return inventory_block,history_block


class StrengthenedReadMutationTests(unittest.TestCase):
    def setUp(self):
        self.inventory_block,self.history_block=strengthened_blocks()
        self.A=Path('/fictional/attempt');self.D=Path('/fictional/destination')
        self.inventory_raw=b'{"/fictional/base":{"size":13}}'
        self.history_raw=b'{"fictional_history":true}\n'
        self.prepared_raw=b'{"fictional_preparation":true}\n'
        self.raw={str(self.A/'input-inventory.json'):self.inventory_raw,str(self.D/'post-disposition-history.json'):self.history_raw,str(self.D/'preparation-result.json'):self.prepared_raw}
        self.outcome={'files':{'inventory':{'path':str(self.A/'input-inventory.json'),'sha256':sha(self.inventory_raw)},'history':{'path':str(self.D/'post-disposition-history.json'),'sha256':sha(self.history_raw)},'preparation_result':{'path':str(self.D/'preparation-result.json'),'sha256':sha(self.prepared_raw)}}}
        # An earlier fake successful hash is deliberately recorded before the
        # later read. Only the emitted block's exact expected SHA may authorize it.
        self.earlier_hashes={path:sha(raw)for path,raw in self.raw.items()}
        self.reads=[]
    def read(self,path,expected=None):
        raw=self.raw[str(path)];self.reads.append((str(path),expected))
        assert expected is None or sha(raw)==expected,'later metadata differs from exact descriptor'
        return raw
    def run_block(self,text):
        namespace={'A':self.A,'D':self.D,'outcome':self.outcome,'pins':{'/fictional/base':'1'*64},'json':json,'read':self.read,'obj':lambda path,expected=None:json.loads(self.read(path,expected))}
        exec(compile(text,'<exact-generated-strengthened-read-block>','exec'),namespace)
        return namespace
    def test_exact_inventory_parse_is_sha_bound(self):
        namespace=self.run_block(self.inventory_block)
        self.assertEqual(namespace['inventory'],json.loads(self.inventory_raw))
        self.assertEqual(self.reads,[(str(self.A/'input-inventory.json'),sha(self.inventory_raw))])
    def test_exact_history_and_preparation_parses_are_sha_bound(self):
        namespace=self.run_block(self.history_block)
        self.assertIs(namespace['history_raw'],self.history_raw)
        self.assertIs(namespace['prepared_raw'],self.prepared_raw)
        self.assertEqual(self.reads,[(str(self.D/'preparation-result.json'),sha(self.prepared_raw)),(str(self.D/'post-disposition-history.json'),sha(self.history_raw))])
    def test_changed_later_inventory_refuses_after_earlier_hash(self):
        path=str(self.A/'input-inventory.json');self.raw[path]=b'{"/fictional/base":{"size":14}}'
        self.assertEqual(self.earlier_hashes[path],self.outcome['files']['inventory']['sha256'])
        with self.assertRaises(AssertionError):self.run_block(self.inventory_block)
    def test_changed_later_history_refuses_after_earlier_hash(self):
        path=str(self.D/'post-disposition-history.json');self.raw[path]=b'{"fictional_history":false}\n'
        self.assertEqual(self.earlier_hashes[path],self.outcome['files']['history']['sha256'])
        with self.assertRaises(AssertionError):self.run_block(self.history_block)
    def test_changed_later_preparation_refuses_after_earlier_hash(self):
        path=str(self.D/'preparation-result.json');self.raw[path]=b'{"fictional_preparation":false}\n'
        self.assertEqual(self.earlier_hashes[path],self.outcome['files']['preparation_result']['sha256'])
        with self.assertRaises(AssertionError):self.run_block(self.history_block)
    def test_wrong_fixed_inventory_path_refuses(self):
        self.outcome['files']['inventory']['path']='/fictional/another'
        with self.assertRaises(AssertionError):self.run_block(self.inventory_block)
        self.assertFalse(self.reads)
    def test_wrong_fixed_history_or_preparation_path_refuses(self):
        for field in ('history','preparation_result'):
            with self.subTest(field=field):
                original=self.outcome['files'][field]['path'];self.outcome['files'][field]['path']='/fictional/another'
                with self.assertRaises(AssertionError):self.run_block(self.history_block)
                self.outcome['files'][field]['path']=original
        self.assertFalse(self.reads)


if __name__=='__main__':unittest.main()
