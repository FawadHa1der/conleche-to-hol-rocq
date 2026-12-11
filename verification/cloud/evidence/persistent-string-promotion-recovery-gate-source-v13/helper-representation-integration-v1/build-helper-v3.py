#!/usr/bin/env python3
"""Source-only, exclusive derivation of the closed historical-provider integration."""
import ast
import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path('/workspace/conleche-to-hol-rocq')
H = ROOT/'verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13'
BASE = H/'routes/recovery_operational_v13.draft03.py'
BASE_SHA = '101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6'
OUT = pathlib.Path(__file__).parent

def sha(raw): return hashlib.sha256(raw).hexdigest()
def require(ok, message):
    if not ok: raise ValueError(message)
def replace_once(text, old, new):
    require(text.count(old)==1, 'exact source occurrence: '+old[:100])
    return text.replace(old,new,1)
def functions(source):
    return {n.name:ast.get_source_segment(source,n) for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def generate(source, descriptors):
    require(sha(source.encode())==BASE_SHA,'exact frozen helper baseline')
    require(type(descriptors)is dict and set(descriptors)=={'provider','policy','verifier'},'three explicit physical source descriptors')
    for value in descriptors.values():
        require(type(value)is dict and set(value)=={'path','sha256'} and type(value['path'])is str and value['path'].startswith(str(H)+'/') and type(value['sha256'])is str and len(value['sha256'])==64 and all(c in '0123456789abcdef'for c in value['sha256']),'concrete source descriptor')
    before=functions(source);changed={}
    def edit(name, pairs):
        body=before[name]
        for old,new in pairs:body=replace_once(body,old,new)
        changed[name]=body
    keyword=', *, representation_provider'
    edit('bundle_checks',[
      ('def bundle_checks(inputs, bundle, modules, legacy, previous):','def bundle_checks(inputs, bundle, modules, legacy, previous, *, representation_provider):'),
      ("    captured={p:inputs.raw({'path':p,'sha256':h}) for p,h in expected_map.items()}\n    need(nat(summary['captured_file_count'],'capture count')==len(captured) and\n         nat(summary['captured_total_bytes'],'capture bytes')==sum(map(len,captured.values())),'capture complete counts')",
       "    need(expected_map.get(V13_HOL_FAILED_WHOLE['path'])==V13_HOL_FAILED_WHOLE['sha256'],\n         'exact represented historical failed HOL whole')\n    physical_capture={p:h for p,h in expected_map.items() if p!=V13_HOL_FAILED_WHOLE['path']}\n    captured={p:inputs.raw({'path':p,'sha256':h}) for p,h in physical_capture.items()}\n    need(nat(summary['captured_file_count'],'capture count')==len(captured)+1 and\n         nat(summary['captured_total_bytes'],'capture bytes')==sum(map(len,captured.values()))+V13_HOL_FAILED_WHOLE_BYTES,\n         'capture complete logical counts with exact historical whole representation')"),
      ("    captured[bundle['root_observation']['path']]=inputs.raw(bundle['root_observation'])\n    # Full source-authenticated post validation, never merely shape/count checks.\n    checked=post['validate'](capsule,captured)",
       "    captured[bundle['root_observation']['path']]=inputs.raw(bundle['root_observation'])\n    logical_captured={**expected_map,bundle['root_observation']['path']:bundle['root_observation']['sha256']}\n    physical_captured={**physical_capture,bundle['root_observation']['path']:bundle['root_observation']['sha256']}\n    # The provider calls only the unchanged pinned post validator with real whole bytes.\n    checked=representation_provider.fixed_post_replay(capsule,physical_captured,logical_captured)\n    captured=None"),
      ("    context=guard['validate_recovery'](inputs,recovery,inputs.doc(refs['producer_plan']),same,post['strict_json'])",
       "    historical_peer=inputs.doc(V13_HOL_GUARD_PEER)\n    whole_scope=representation_provider.open_whole_map('helper.bundle_checks.guard_validate_peer',\n        V13_HOL_GUARD_PEER,historical_peer['checked_files'])\n    context=guard['validate_recovery'](whole_scope.reader(inputs),recovery,inputs.doc(refs['producer_plan']),same,post['strict_json'])\n    whole_scope.finish()")])
    edit('later_history',[
      ('def later_history(inputs, history_ref, context, legacy, parser):','def later_history(inputs, history_ref, context, legacy, parser, *, representation_provider):'),
      ('v13_generation7_collected_pair(inputs,job,legacy,history)','v13_generation7_collected_pair(inputs,job,legacy,history,representation_provider=representation_provider)'),
      ('v13_failed_job_controls(inputs,job,legacy)','v13_failed_job_controls(inputs,job,legacy,representation_provider=representation_provider)'),
      ("        v10_historical_checked_map(inputs,review['checked_files'],legacy,history)",
       "        if type(job['session_id'])is int and job['session_id']==48634:\n            v13_representation_checked_map(inputs,review['checked_files'],legacy,history,representation_provider,\n                'failed48634.final_peer_checked',record['independent_review'])\n        else:\n            v10_historical_checked_map(inputs,review['checked_files'],legacy,history)")])
    edit('v13_failed_job_controls',[
      ('def v13_failed_job_controls(inputs,job,legacy):','def v13_failed_job_controls(inputs,job,legacy, *, representation_provider):'),
      ('    v10_historical_checked_map(inputs,declared_inputs,legacy,history)\n    v10_historical_checked_map(inputs,declared_raw,legacy,history)',
       "    v13_representation_checked_map(inputs,declared_inputs,legacy,history,representation_provider,\n        'failed48634.declared_inputs',V13_FAILED_RECEIPT_METADATA)\n    v13_representation_checked_map(inputs,declared_raw,legacy,history,representation_provider,\n        'failed48634.declared_raw',V13_FAILED_RECEIPT_METADATA)")])
    edit('v13_generation7_template_argv',[
      ('def v13_generation7_template_argv(inputs,legacy,history):','def v13_generation7_template_argv(inputs,legacy,history, *, representation_provider):'),
      ('    for record in (review,peer):',"    for record,tag,source_ref in ((review,'archive87576.source_root_checked',V13_G7_ANCHORS['source_root']),\n                                  (peer,'archive87576.source_peer_checked',V13_G7_ANCHORS['source_peer'])):"),
      ("        v10_historical_checked_map(inputs,record['checked_files'],legacy,history)","        v13_representation_checked_map(inputs,record['checked_files'],legacy,history,representation_provider,tag,source_ref)")])
    edit('v13_generation7_preservation_receipt',[
      ('def v13_generation7_preservation_receipt(inputs,job,outcome,argv,legacy,history):','def v13_generation7_preservation_receipt(inputs,job,outcome,argv,legacy,history, *, representation_provider):'),
      ('    v10_historical_checked_map(inputs,expected_inputs,legacy,history)',"    v13_representation_checked_map(inputs,expected_inputs,legacy,history,representation_provider,\n        'archive87576.expected_inputs',V13_G7_ANCHORS['receipt'])")])
    edit('v13_generation7_collected_pair',[
      ('def v13_generation7_collected_pair(inputs,job,legacy,history):','def v13_generation7_collected_pair(inputs,job,legacy,history, *, representation_provider):'),
      ('v13_generation7_template_argv(inputs,legacy,history)','v13_generation7_template_argv(inputs,legacy,history,representation_provider=representation_provider)'),
      ("    v10_historical_checked_map(inputs,root['checked_files'],legacy,history)","    v13_representation_checked_map(inputs,root['checked_files'],legacy,history,representation_provider,\n        'archive87576.root_actual_checked',V13_G7_ANCHORS['root_actual'])"),
      ('v13_generation7_preservation_receipt(inputs,job,outcome,argv,legacy,history)','v13_generation7_preservation_receipt(inputs,job,outcome,argv,legacy,history,representation_provider=representation_provider)')])
    edit('validate',[
      ('def validate(snapshot,bound,gate,gate_ref,v7plan,baseplan,previous,legacy,modules):','def validate(snapshot,bound,gate,gate_ref,v7plan,baseplan,previous,legacy,modules, *, representation_provider=None):'),
      ('    inputs.all();source_reviews(inputs)',"    inputs.all();source_reviews(inputs)\n    if representation_provider is None:\n        representation_provider=new_representation_provider(inputs)\n        representation_phase='guard.validate'\n    else:\n        representation_provider.assert_same_physical_map(inputs.pins,inputs.buffers)\n        representation_phase='materializer.validate'\n    representation_provider.begin_phase(representation_phase)"),
      ("bundle_checks(inputs,gate['auditor_bundle'],modules,legacy,previous)","bundle_checks(inputs,gate['auditor_bundle'],modules,legacy,previous,representation_provider=representation_provider)"),
      ("later_history(inputs,gate['post_disposition_history'],context,legacy,modules['post']['strict_json'])","later_history(inputs,gate['post_disposition_history'],context,legacy,modules['post']['strict_json'],representation_provider=representation_provider)"),
      ("    return {'gate':gate_ref", "    historical_representation=representation_provider.finish_phase()\n    return {'historical_representation':historical_representation,'gate':gate_ref")])
    for name,body in changed.items():source=replace_once(source,before[name],body)
    additions='''

# Explicit historical representation integration; current physical readers stay unchanged.
V13_REPRESENTATION_SOURCES = @DESCRIPTORS@
V13_HOL_FAILED_WHOLE = {'path': E+'/hol-completed-audit-failure-preserved-v1/whole-failed-audit-generation.tar.gz',
    'sha256':'3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05'}
V13_HOL_FAILED_WHOLE_BYTES = 132759064
V13_HOL_GUARD_PEER = {'path': CLOUD+'/hol-remaining100-independent-recovery-review-v2.json',
    'sha256':'0a0846f4a85cdf29760d56b58b29a618f12e8099162a30ec90e4f48153306ecf'}

def new_representation_provider(inputs):
    need(not hasattr(inputs,'_v13_representation_factory_started'),'one helper factory attempt per retained physical input owner')
    inputs._v13_representation_factory_started=True
    need(set(inputs.buffers)==set(inputs.pins),'all physical bytes retained before shared provider owner')
    source=inputs.raw(V13_REPRESENTATION_SOURCES['provider'])
    policy=inputs.raw(V13_REPRESENTATION_SOURCES['policy'])
    verifier=inputs.raw(V13_REPRESENTATION_SOURCES['verifier'])
    namespace={'__name__':'_v13_fixed_historical_representation','__file__':V13_REPRESENTATION_SOURCES['provider']['path']}
    exec(compile(source,'<pinned-v13-historical-provider>','exec',dont_inherit=True,optimize=0),namespace)
    need(namespace['POLICY_PATH']==V13_REPRESENTATION_SOURCES['policy']['path'] and
         namespace['POLICY_SHA']==V13_REPRESENTATION_SOURCES['policy']['sha256'] and
         namespace['VERIFIER_SHA']==V13_REPRESENTATION_SOURCES['verifier']['sha256'],
         'exact separately pinned provider policy/verifier handoff')
    owner=namespace['create_owner'](inputs.pins,inputs.buffers)
    provider=namespace['make_provider'](owner,verifier)
    provider.assert_same_physical_map(inputs.pins,inputs.buffers)
    inputs._v13_representation_provider=provider
    return provider

def v13_representation_checked_map(inputs,pins,legacy,history,provider,operation_tag,source_ref):
    scope=provider.open_g7_map(operation_tag,source_ref,pins)
    represented=scope.represented_refs
    for path,sha in pins.items():
        if path in represented:
            scope.file(path,sha)
        else:
            v10_historical_checked_map(inputs,{path:sha},legacy,history)
    represented=None
    return scope.finish()
'''.replace('@DESCRIPTORS@',repr(descriptors))
    source=source+additions
    after=functions(source)
    require(set(after)-set(before)=={'new_representation_provider','v13_representation_checked_map'},'only two added functions')
    require({k for k in before if before[k]!=after[k]}==set(changed),'exact seven changed definitions')
    require(before['Inputs']==after['Inputs'],'unchanged physical Inputs class')
    return source,sorted(changed)

def main():
    require(len(sys.argv)==2,'explicit frozen descriptor JSON parameter file')
    parameters=pathlib.Path(sys.argv[1]);raw=parameters.read_bytes();require(len(raw)<=16384,'bounded parameters')
    descriptors=json.loads(raw)
    for value in descriptors.values():
        p=pathlib.Path(value['path']);require(p.stat().st_size<=16*2**20,'bounded selected source');require(sha(p.read_bytes())==value['sha256'],'selected source digest')
    source,changed=generate(BASE.read_text(),descriptors)
    result=OUT/'recovery_operational_v13.represented.py'
    with result.open('x')as f:f.write(source)
    report={'schema':'promotion_v13_historical_helper_source_derivation_v1','baseline':{'path':str(BASE),'sha256':BASE_SHA},
      'source':{'path':str(result),'sha256':sha(source.encode())},'provider_sources':descriptors,'changed_definitions':changed,
      'parameters':{'path':str(parameters),'sha256':sha(raw)},'input_class_unchanged':True,'new_functions':['new_representation_provider','v13_representation_checked_map'],
      'source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    with (OUT/'source-generation.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
    print(json.dumps(report,sort_keys=True))

if __name__=='__main__':main()
