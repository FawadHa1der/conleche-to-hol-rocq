"""Independent fictional checks of runtime consumer, not production acceptance."""
import copy
from pathlib import Path
import runpy
import unittest

HERE=Path(__file__).resolve().parent
F=runpy.run_path(str(HERE/'runtime-consumer/test_runtime_receipt_source_v8.py'))
C=F['consumer']

class IndependentRuntimeConsumer(unittest.TestCase):
    def test_private_reference_stays_nonproof(self):
        bundle,binding=F['fixture']();result=F['replay'](bundle,binding)
        self.assertFalse(result['proof_acceptance']);self.assertFalse(result['full_port_complete'])
    def test_outer_held_session_and_group_refuse(self):
        for key in ('session','pgrp'):
            bundle,binding=F['fixture']();outer=C.decode_json(bundle['outer-terminal.json'])
            held=F['proc'](100,50,'Z');held[key]=999
            outer['held_supervisor_stat']=F['raw_stat'](held);bundle['outer-terminal.json']=F['encoded'](outer)
            with self.subTest(key=key),self.assertRaises(ValueError):F['replay'](bundle,binding)
    def test_outer_raw_stat_multiline_refuse(self):
        bundle,binding=F['fixture']();outer=C.decode_json(bundle['outer-terminal.json'])
        outer['held_supervisor_stat']+=outer['held_supervisor_stat'];bundle['outer-terminal.json']=F['encoded'](outer)
        with self.assertRaises(ValueError):F['replay'](bundle,binding)
    def test_native_raw_stat_multiline_refuse(self):
        bundle,binding=F['fixture']();capture=C.decode_json(bundle['capture.json'])
        item=capture['native_checks']['start.txt']['processes'][0]
        item['stat_before']+=item['stat_before'];bundle['capture.json']=F['encoded'](capture)
        with self.assertRaises(ValueError):F['replay'](bundle,binding)
    def test_float_snapshot_kind_refuse(self):
        rows=F['input_rows']({'/fictional/input':'e'*64})
        for row in rows:
            for side in ('before','after'):row[side]['paths']['/fictional/input'][0][2]=32768.0
            row['result']['terminal_observations']['paths_sha256']=C.mapping_sha(row['before']['paths'])
        with self.assertRaises(ValueError):C._input_observations(rows,{'/fictional/input':'e'*64})
    def test_claimed_canonical_alias_refuse(self):
        rows=F['input_rows']({'/fictional/input':'e'*64})
        for row in rows:
            for side in ('before','after'):
                paths=row[side]['paths'];paths['/fictional/input']=[[1,12,40960,'missing',[1,2,3]],'/fictional/target']
                paths['/fictional/target']=[[1,13,32768,None,[1,2,3]],'/fictional/target']
            terminal=row['result']['terminal_observations'];terminal['paths_sha256']=C.mapping_sha(row['before']['paths']);terminal['path_count']=4
        with self.assertRaises(ValueError):C._input_observations(rows,{'/fictional/input':'e'*64})
    def test_external_anchors_never_accept_null_template(self):
        bundle,binding=F['fixture']()
        with self.assertRaises(ValueError):C.consume_runtime(bundle,C.anchor_template(),{}, {})

if __name__=='__main__':unittest.main()
