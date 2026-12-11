"""Finite source-reader analysis only; no source consumer, runtime or control call."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={}
def read(path,sha=None):
 p=Path(path);assert p.is_relative_to(C)and not p.is_symlink();raw=p.read_bytes();assert len(raw)<=16*2**20
 h=hashlib.sha256(raw).hexdigest();assert sha is None or sha==h
 assert str(p)not in checked or checked[str(p)]==h;checked[str(p)]=h;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
generation=doc(D/'capture-packet-generation-v1/source-generation.json','908680e5e0aa73e14fb7458566af2844f861f7a30def833fef4823223e2864ff')
outputs=generation['outputs'];assert len(outputs)==6
for path,ref in outputs.items():assert ref['path']==path and len(read(path,ref['sha256']))==ref['bytes']
H=E/'persistent-string-promotion-boundary-preparation-source-v9'
prepare=read(H/'prepare.py','925277ef910d02dfdeb7f1d8ebb01ad23ad807d52c6aea8c870a91a926e8bbd8').decode()
confirm=read(H/'acceptance/confirm-preparation.candidate.py','7bd9e63cbd564c6855c62ec3f1df3f1c8ad97ccac0643b6ec592ffa052b528c3').decode()
issuer_path=E/'persistent-string-promotion-boundary-preparation-root-launch-v9/issue-request.py'
issuer=read(issuer_path,'5bc926feb64d76445a38d0082517018ef13667e0954d19d78ef9580e2f17be34').decode()
adapter_path=E/'persistent-string-promotion-v13-control-adapter-source-v1/build.draft02.py'
adapter=read(adapter_path,'ff6c53226d00b23c3c18f869cbead411806bdf81ba8b0980227d07e01b577f87').decode()
extras={
 str(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'):'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71',
 str(C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json'):'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188',
 str(E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py'):'016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277',
 str(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'):'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'}
for path,sha in extras.items():read(path,sha)
complete={**{path:ref['sha256']for path,ref in outputs.items()},**extras};assert len(complete)==10
required={str(H/'prepare.py'):outputs[str(H/'prepare.py')]['sha256'],str(H/'command-template.json'):outputs[str(H/'command-template.json')]['sha256'],str(H/'root-request-template.json'):outputs[str(H/'root-request-template.json')]['sha256'],**extras};assert len(required)==7
binding_path=D/'boundary-bindings.draft.json';binding=doc(binding_path,'7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f')
selected_history_path=D/'history-selection.json';selected_history=doc(selected_history_path,'43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc')
assert len(binding['input_refs'])==15714
summary_paths=list(extras)[2:]
assert all(binding['input_refs'].get(path)==extras[path]for path in summary_paths)
# Exact source markers establish whether a nested map is traversed. No source is loaded.
assert "runner_review,{str(SELF):source_sha,str(MATERIALIZER):MATERIALIZER_SHA,str(MATERIALIZER_REVIEW):MATERIALIZER_REVIEW_SHA,HISTORICAL_SUMMARY_SOURCE['path']:HISTORICAL_SUMMARY_SOURCE['sha256'],HISTORICAL_SUMMARY_POLICY['path']:HISTORICAL_SUMMARY_POLICY['sha256']}"in prepare
assert "binding_raw=metadata_read(request['binding'])"in prepare
assert "review['checked_files'][str(H/'root-request-template.json')]"in issuer
assert "review['command_template']"in issuer
assert "review['checked_files'][command_ref['path']]==command_ref['sha256']"in issuer
assert "request['runner_root_source_review']=={'path':review_path,'sha256':None}"in adapter
assert "binding=obj(binding_path,'7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f')"in confirm
assert "selected_history=obj(E/'persistent-string-promotion-boundary-selection-v10-draft/history-selection.json','43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc')"in confirm
assert "for descriptor in request.values():"in confirm
assert "value['checked_files']"not in confirm and "review['checked_files']"not in confirm
def fn_lines(raw):
 return {n.name:{'line':n.lineno,'end_line':n.end_lineno}for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)}
record={'schema':'promotion_v13_capture_concrete_reader_analysis_v1','reviewer':'/root/control_adapters/request_controls_peer','analysis_completed':True,'checked_source_metadata':dict(sorted(checked.items())),'actual_six_output_generation':{'path':str(D/'capture-packet-generation-v1/source-generation.json'),'sha256':'908680e5e0aa73e14fb7458566af2844f861f7a30def833fef4823223e2864ff'},'recommended_complete_operational_capture_root_checked_files':dict(sorted(complete.items())),'recommended_count':10,'strict_reader_required_checked_files_subset':dict(sorted(required.items())),'strict_required_count':7,'root_record_additional_required_fields':{'issuer':'root','source_review_passed':True,'blocking_findings':[],'recorded_utc':'actual root review issuance time, never supplied by this analysis','command_template':{'path':str(H/'command-template.json'),'sha256':outputs[str(H/'command-template.json')]['sha256']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},'binding_and_selected_history_required_in_capture_root_checked_files':False,'issuer_source_required_in_capture_root_checked_files':False,'direct_read_dependencies':{'binding':{'path':str(binding_path),'sha256':checked[str(binding_path)],'readers':['prepare.py:219 descriptor equality and :224 authenticated metadata read','confirm-preparation.candidate.py:91 direct fixed SHA read']},'selected_history':{'path':str(selected_history_path),'sha256':checked[str(selected_history_path)],'readers':['confirm-preparation.candidate.py:119 direct fixed SHA read']},'acceptance_contract':{'path':str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json'),'sha256':outputs[str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json')]['sha256'],'readers':['confirm-preparation.candidate.py:130 direct fixed SHA read']},'summary_source_and_policy':{'initial_physical_binding_contains_exact_pairs':True,'readers':['prepare.py:154 historical_summary_api over complete returned retained memory','confirm-preparation.candidate.py:122 authenticated metadata summary validation']},'issuer_source':{'separate_concrete_source_review_and_exact_dispatch_required':True,'later_U_requirement':'Retain through the explicitly reviewed finite capture root-launch directory or control closure; not via capture root checked_files by inference.'}},'initial_binding_membership_of_recommended_pins':{path:binding['input_refs'].get(path)==sha for path,sha in sorted(complete.items())},'reader_anchors':{'prepare':{'source_review':fn_lines(prepare)['source_review'],'main_required_pin_call':222,'separate_binding_read':224,'chronology':fn_lines(prepare)['request_chronology'],'initial_map_capture':229,'retained_summary':154},'issuer_baseline':{'root_review_read_and_flags':[14,16],'template_and_command_pins':[17,20],'late_root_review_SHA':[21,22,35]},'selected_control_adapter':{'root_review_and_source_command_inclusion':[71,72],'request_template_join':[79,80],'late_NULL_rootreview_template':83},'confirmer':{'command_and_terminal_direct_pins':[72,81],'binding_direct_pin':91,'selected_history_direct_pin':119,'request_descriptor_reads':[123,124],'acceptance_contract_direct_pin':130,'own_source_read':131}},'closure_note':'The10-entry recommendation covers all6 generated source/templates plus4 capture implementation dependencies. The strict runtime/source-generator map checks use7 of them. Binding/history and issuer remain separately authenticated source/control dependencies and must remain in their reviewed later U closure; this analysis does not add them to initial S_C or recursively expand root checked_files.','operational_source_or_consumer_loaded':False,'actual_control_invoked':False,'actual_source_review_issued':False,'actual_acceptance_created':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'analysis.json').open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'analysis_sha256':hashlib.sha256((O/'analysis.json').read_bytes()).hexdigest(),'checked_source_metadata':len(checked),'recommended_root_map':10,'strict_required_subset':7,'binding_history_or_issuer_root_map_required':False,'actual_control_invoked':False,'full_port_complete':False},sort_keys=True))
