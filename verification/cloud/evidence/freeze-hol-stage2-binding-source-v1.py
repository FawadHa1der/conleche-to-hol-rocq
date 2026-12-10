"""Freeze additive SOURCE evidence only. Does not open proof/toolchain payloads."""
from pathlib import Path
import hashlib
import json

ROOT=Path(__file__).resolve().parents[3]
CLOUD=ROOT/'verification/cloud'
OUT=CLOUD/'evidence/hol-dynamic-stage2-linux-binding-source-v1'

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def record(path):
    raw=path.read_bytes();return {'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def write(path,value):
    with path.open('x')as stream:json.dump(value,stream,sort_keys=True,indent=2);stream.write('\n')

def main():
    inherited={};preserved={}
    for packet,count,expected in (
        ('hol-dynamic-stage2-linux-source-v1',73,'8bfd00a8cfb3c4388cec056e0c49e3b2b3ce212896f09f90dc98a495c94bfe91'),
        ('hol-dynamic-stage2-linux-supervisor-source-v1',152,'df2b69531c8374b23a690079e31593e82f9311019e1dda3d590c01c786d0f3c5')):
        directory=CLOUD/'evidence'/packet;pinfile=directory/'source-input-pins-v1.json'
        assert sha(pinfile)==expected
        pins=json.loads(pinfile.read_bytes());assert len(pins)==count
        for name,pin in pins.items():
            path=Path(name);assert not path.is_absolute()and '..'not in path.parts and '.proof-native'not in path.parts
            assert record(ROOT/path)==pin,(name,'changed frozen source')
            if name in inherited:assert inherited[name]==pin
            inherited[name]=pin
        for name in ('source-input-pins-v1.json','source-plan-v1.json','manifest-v1.json'):
            path=directory/name;inherited[str(path.relative_to(ROOT))]=record(path)
        preserved[packet]={'pin_map_sha256':expected,'count':count,'all_source_bytes_unchanged':True}
    inputs=dict(inherited)
    sources=[CLOUD/'hol_stage2_linux_binding_v1.py',CLOUD/'hol_stage2_linux_receipt_v1.py',
             CLOUD/'HOL_DYNAMIC_STAGE2_LINUX_BINDING_SOURCE_V1.md',
             CLOUD/'evidence/make-hol-stage2-binding-controls-v1.py',Path(__file__).resolve()]
    excluded={'source-input-pins-v1.json','source-plan-v1.json','manifest-v1.json'}
    sources.extend(path for path in OUT.rglob('*')if path.is_file()and path.name not in excluded)
    for path in sources:
        assert not path.is_symlink()and path.suffix!='.pyc'
        inputs[str(path.relative_to(ROOT))]=record(path)
    write(OUT/'source-input-pins-v1.json',inputs)
    plan={'schema':'hol_stage2_binding_source_plan_v1','scope':'pure source, inert templates and fictional tests only',
          'source_input_count':len(inputs),'source_input_pins_sha256':sha(OUT/'source-input-pins-v1.json'),
          'previous_packets_preserved':preserved,'new_compiles':36,'links':1,'baseline_replays':1,'ordered_dynamic_loads':35,
          'actual_registry_rule':'measured R0 plus exact ordered35; no historical446 assumption',
          'runtime_bundle_members':31,'runtime_protocol_files':21,'generation_job_receipts':39,
          'request_generation':'nonce and fixed paths -> controls-v4 -> compile/link -> metadata/origin/provider -> exact request -> digest file -> separate root activation -> runtime request',
          'native_static_graph_scope':'candidate closure only; actual complete live-worker mappings required before all ACKs',
          'public_validator_positive_fixture':False,'old_unsupplemented_runtime_receipt_acceptable':False,
          'actual_origin_provider_anchors':None,'actual_runtime_anchors':None,'actual_outer_terminal':None,
          'actual_definition_correspondence_and_recursive_kernel_audits':None,
          'root_source_review':None,'source_candidate_ready':False,'execution_authorized':False,
          'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    write(OUT/'source-plan-v1.json',plan)
    manifest={'schema':'hol_stage2_binding_source_manifest_v1','source_input_count':len(inputs),
              'source_input_pins_sha256':sha(OUT/'source-input-pins-v1.json'),'source_plan_sha256':sha(OUT/'source-plan-v1.json'),
              'binder_sha256':sha(CLOUD/'hol_stage2_linux_binding_v1.py'),'consumer_sha256':sha(CLOUD/'hol_stage2_linux_receipt_v1.py'),
              'actual_result':None,'actual_origin':None,'actual_providers':None,'actual_runtime':None,'actual_outer_terminal':None,
              'root_source_review':None,'source_candidate_ready':False,'execution_authorized':False,
              'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    write(OUT/'manifest-v1.json',manifest)
    print(json.dumps({'source_inputs':len(inputs),'manifest_sha256':sha(OUT/'manifest-v1.json'),'all_prior73_and152_inputs_unchanged':True}))

if __name__=='__main__':main()
