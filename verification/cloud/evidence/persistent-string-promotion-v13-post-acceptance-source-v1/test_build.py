"""Fictional held transforms only; no generated operational source execution."""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest

H=Path(__file__).absolute().parent
spec=importlib.util.spec_from_file_location('fictional_source_fixtures',H/'fictional_source_fixtures.py')
fixture=importlib.util.module_from_spec(spec);spec.loader.exec_module(fixture)
B=fixture.load_builder()
FRAGMENT=(H/'metadata_summary.py').read_bytes()
CURRENT=(H.parent/'persistent-string-promotion-v13-post-current-base-fragment-v1/current_base.py').read_bytes()


class HeldBuilderTests(unittest.TestCase):
    def call(self,role,parameters=None,metadata=None,baseline=None,fragment=None,current=None):
        p,m=fixture.make_fixture(role)
        return B['build_consumer'](role,Path(B['BASELINES'][role][0]).read_bytes()if baseline is None else baseline,FRAGMENT if fragment is None else fragment,p if parameters is None else parameters,m if metadata is None else metadata,current_base_fragment=CURRENT if current is None else current)

    def test_two_roles_derive_only_in_memory(self):
        for role in B['BASELINES']:
            raw,report=self.call(role);ast.parse(raw)
            self.assertEqual(hashlib.sha256(raw).hexdigest(),report['candidate_sha256'])
            for key in ('operational_source_placement_performed','actual_acceptance_created','provider_or_payload_operation_performed','execution_authorization','proof_acceptance','full_port_complete'):self.assertIs(report[key],False)

    def test_exact_five_helper_definitions_embedded(self):
        expected=B['definitions'](FRAGMENT.decode())
        for role in B['BASELINES']:
            raw,report=self.call(role);defs=B['definitions'](raw.decode())
            self.assertEqual(set(report['added_definitions']),B['FRAGMENT_NAMES'])
            for name,text in expected.items():self.assertEqual(defs[name],text)

    def test_preparation_old_functions_and_three_strengthened_reads(self):
        raw,report=self.call('preparation');source=raw.decode()
        old=B['definitions'](Path(B['BASELINES']['preparation'][0]).read_text())
        new=B['definitions'](source)
        self.assertEqual(len(old),4)
        for name,value in old.items():self.assertEqual(new[name],value)
        self.assertEqual(len(report['strengthened_metadata_reads']),3)
        self.assertIn("inventory=obj(A/'input-inventory.json',inventory_ref['sha256'])",source)
        self.assertIn("prepared_raw=read(D/'preparation-result.json',prepared_ref['sha256'])",source)
        self.assertIn("history_raw=read(D/'post-disposition-history.json',history_ref['sha256'])",source)
        self.assertIn("for descriptor in outcome['files'].values():read(descriptor['path'],descriptor['sha256'])",source)
        self.assertIn("assert read(D/'post-disposition-history.json')==canonical(history) and read(D/'preparation-result.json')==canonical(prepared)",source)
        self.assertLess(source.index("assert canonical(prepared['required_absent_pids'])==canonical(selected_history['control_pids'])"),source.index('validate_initial_preparation_summary(prepared,pins,inventory,history_raw,'))

    def test_preparation_exact_original_count_total_and_history_increment(self):
        raw,report=self.call('preparation');source=raw.decode()
        self.assertIn("outcome['captured_input_count']==outcome['second_full_read_count']==outcome['final_identity_check_count']==3",source)
        self.assertIn("outcome['captured_input_bytes']==5000000",source)
        self.assertIn("'input_count':3,'input_bytes_per_pass':5000000,'complete_input_count_with_history':4",source)
        self.assertEqual(report['exact_literal_hit_counts']['13200'],4)
        self.assertEqual(report['exact_literal_hit_counts']['1930776005'],4)
        self.assertIn('len(prepared[\'leaders\'])==704',source)
        self.assertIn("len(prepared['required_absent_pids'])==68",source)

    def test_nonpreparation_schemas_and_pretty_bytes_remain(self):
        for role in B['BASELINES']:
            old=Path(B['BASELINES'][role][0]).read_bytes();new,_=self.call(role)
            strings=lambda source:{n.value for n in ast.walk(ast.parse(source))if isinstance(n,ast.Constant)and type(n.value)is str and n.value.startswith('persistent_string_')}
            before,after=strings(old),strings(new)
            removed=before-after
            self.assertEqual(removed,{'persistent_string_promotion_v8_boundary_preparation_v1'}if role=='preparation'else {'persistent_string_promotion_v7_recovery_source_plan_v1'})
        source=self.call('writer_post')[0].decode()
        self.assertIn("'schema':'persistent_string_promotion_v8_materialized_boundary_v1'",source)
        self.assertIn('len(expected_result)==14',source)
        self.assertIn('len(expected_gate)==26',source)
        self.assertIn("read.raw(files['gate'])==encode(gate)",source)

    def test_writer_all_other_definitions_byte_identical(self):
        raw,report=self.call('writer_post')
        old=B['definitions'](Path(B['BASELINES']['writer_post'][0]).read_text());new=B['definitions'](raw.decode())
        self.assertEqual(report['changed_existing_definitions'],['current_base','verify'])
        for name,value in old.items():
            if name not in ('current_base','verify'):self.assertEqual(new[name],value)
        self.assertEqual(new['current_base'],B['definitions'](CURRENT.decode())['current_base'])

    def test_writer_summary_validated_before_exact_boundary_inclusion(self):
        raw,_=self.call('writer_post');source=raw.decode();verify=B['definitions'](source)['verify']
        call='validated_historical_summary=validate_writer_summary_metadata(original,binding,materialized,pins,docs[\'inventory\'],read.raw)'
        self.assertLess(verify.index(call),verify.index('expected_boundary='))
        self.assertIn("'historical_representation':validated_historical_summary",verify)
        self.assertIn("same(materialized,expected_result)",verify)
        self.assertIn("total=inventory_and_journals(pins,docs['inventory'],docs['first-pass.jsonl'],docs['second-pass.jsonl'])",verify)
        self.assertEqual(source.count("total_seconds()<=120"),2)

    def test_wrong_baseline_fragment_and_current_base_refuse(self):
        for role in B['BASELINES']:
            with self.assertRaises(ValueError):self.call(role,baseline=b'fictional bad source')
            with self.assertRaises(ValueError):self.call(role,fragment=FRAGMENT+b'\n')
        with self.assertRaises(ValueError):self.call('writer_post',current=CURRENT+b'\n')

    def test_every_pending_descriptor_refuses(self):
        for role in B['BASELINES']:
            p,m=fixture.make_fixture(role)
            for key in p['descriptors']:
                changed=copy.deepcopy(p);changed['descriptors'][key]=None
                with self.assertRaises(ValueError):self.call(role,parameters=changed,metadata=m)

    def test_every_pending_path_refuses(self):
        for role in B['BASELINES']:
            p,m=fixture.make_fixture(role)
            for key in p['paths']:
                changed=copy.deepcopy(p);changed['paths'][key]=None
                with self.assertRaises(ValueError):self.call(role,parameters=changed,metadata=m)

    def test_wrong_metadata_bytes_refuse(self):
        for role in B['BASELINES']:
            p,m=fixture.make_fixture(role)
            for key in p['descriptors']:
                changed=dict(m);changed[p['descriptors'][key]['path']]+=b'\n'
                with self.assertRaises(ValueError):self.call(role,parameters=p,metadata=changed)

    def test_missing_or_wrong_preparation_census_refuses(self):
        p,m=fixture.make_fixture('preparation')
        for field,value in [('input_count',None),('input_count',True),('input_count',16384),('input_count',2),('input_bytes',None),('input_bytes',True),('input_bytes',2*2**30+1)]:
            changed=copy.deepcopy(p);changed[field]=value
            with self.assertRaises(ValueError):self.call('preparation',parameters=changed,metadata=m)

    def test_writer_disallows_source_census_estimates(self):
        p,m=fixture.make_fixture('writer_post')
        for key in ('input_count','input_bytes'):
            changed=copy.deepcopy(p);changed[key]=1
            with self.assertRaises(ValueError):self.call('writer_post',parameters=changed,metadata=m)

    def test_unknown_parameter_fields_and_authority_flags_refuse(self):
        for role in B['BASELINES']:
            p,m=fixture.make_fixture(role)
            changed=copy.deepcopy(p);changed['extra']=False
            with self.assertRaises(ValueError):self.call(role,parameters=changed,metadata=m)
            for field in B['FALSE']:
                changed=copy.deepcopy(p);changed[field]=True
                with self.assertRaises(ValueError):self.call(role,parameters=changed,metadata=m)

    def test_builder_has_no_operational_entrypoint_or_filesystem_calls(self):
        tree=ast.parse((H/'build.py').read_bytes())
        self.assertFalse(any(isinstance(n,ast.If)for n in tree.body))
        forbidden={'read_bytes','read_text','write_bytes','write_text','open','mkdir','stat','lstat','resolve','prepare','materialize'}
        self.assertFalse(any(isinstance(n,ast.Call)and ((isinstance(n.func,ast.Name)and n.func.id in forbidden)or(isinstance(n.func,ast.Attribute)and n.func.attr in forbidden))for n in ast.walk(tree)))


if __name__=='__main__':unittest.main()
