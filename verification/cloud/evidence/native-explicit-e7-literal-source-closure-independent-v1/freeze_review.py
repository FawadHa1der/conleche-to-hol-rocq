"""Seal independent literal-header source review and preserved harness history."""
from pathlib import Path
import datetime
import hashlib
import json
import stat

ROOT=Path('/workspace/conleche-to-hol-rocq')
C=ROOT/'verification/cloud'
E=C/'evidence'
OUT=Path(__file__).resolve().parent
PACK=E/'native-explicit-e7-literal-source-closure-v18'
CHECKED={}
GZIP=E/'native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conagua-inventory.json.gz'

def need(value,reason):
    if not value:raise ValueError(reason)
def identity(s):return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def bind(path,expected=None,size=None):
    p=Path(path)
    if not p.is_absolute():p=ROOT/p
    need(p.is_relative_to(C) and p.resolve(strict=True)==p,'repository retained source path')
    need(p.suffix in {'.lean','.json','.py','.toml','.md','.log','.stderr','.txt','.nul'} or p==GZIP,'source/metadata file only')
    a=p.lstat();need(stat.S_ISREG(a.st_mode) and a.st_nlink==1,'regular single-link file')
    h=hashlib.sha256();n=0
    with p.open('rb')as f:
        while raw:=f.read(1048576):h.update(raw);n+=len(raw)
    need(identity(a)==identity(p.lstat()),'changed source read')
    row=dict(bytes=n,sha256=h.hexdigest(),identity=identity(a))
    need(expected is None or row['sha256']==expected,'hash mismatch '+str(p))
    need(size is None or n==size,'byte mismatch')
    need(str(p)not in CHECKED or CHECKED[str(p)]==row,'changed source across reads')
    CHECKED[str(p)]=row
    return dict(path=str(p.relative_to(ROOT)),bytes=n,sha256=row['sha256'])
def load(path,expected=None):
    ref=bind(path,expected);return json.loads((ROOT/ref['path']).read_bytes())
def save(path,value):
    raw=(json.dumps(value,indent=2,sort_keys=True,ensure_ascii=False,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(raw)
    return dict(path=str(path.relative_to(ROOT)),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
def members(p):
    need(p.is_relative_to(C) and p.resolve(strict=True)==p,'selected repository member')
    s=p.lstat()
    if stat.S_ISREG(s.st_mode):
        need(s.st_nlink==1 and p.suffix in {'.lean','.json','.py','.md','.log','.stderr'},'selected source/history leaf')
        return [str(p.relative_to(ROOT))]
    need(stat.S_ISDIR(s.st_mode),'selected directory only')
    result=[]
    for child in sorted(p.iterdir()):result.extend(members(child))
    return result

def main():
    pins=load(OUT/'input-pins.json','ccf95d492aebe1e0bf0a22b333f1913b91b3753735a2524b30f4bfbf12f61141')
    for path,row in pins['files'].items():bind(path,row['sha256'],row['bytes'])
    checks=load(OUT/'source-checks.json','f73108a394e82a3c6e8a734ad440d28d966703f7a2e3e7d093426a4e28ac1c14')
    need(checks['author_pins_rehashed']==checks['historical_pin_identities_equal']==4939,'all author pins/identities')
    tests=load(OUT/'adversarial-results-v2.json')
    need(tests['total']==tests['passed']==185 and tests['failed']==[],'adversarial outcomes')
    need(sum(x['expected']=='positive'for x in tests['cases'])==34,'positive count')
    need(sum(x['expected']=='refusal'for x in tests['cases'])==151,'refusal count')
    exact=load(OUT/'exact-tool-results.json')
    need(exact['source_check_terminal']['tool_result']['exit_code']==0,'source replay terminal')
    need(exact['adversarial_v1_failed_start']['tool_result']['exit_code']==1,'preserved harness failure')
    need(exact['adversarial_v2_terminal']['tool_result']['exit_code']==0,'successful adversarial successor')
    successor=load(OUT/'adversarial-harness-successor-v2.json')
    bind(OUT/'adversarial_checks.py',successor['preserved_v1_sha256'])
    bind(OUT/'adversarial_checks_v2.py',successor['v2_sha256'])
    closure=load(PACK/'closure.json','a0f1f0231111c86e4c76c47e58ef4ae0dbf4e235954534bd885d46a1f51f490b')
    index=load(PACK/'files.json','0fbc308024e13fa607a84a9eb04286c9990d476f0aafc848636990a4417587d8')['files']
    identities=load(PACK/'identities.json')['files']
    need(set(index)==set(identities),'payload identity membership')
    root_files=set()
    for root in closure['roots']:
        names=members(ROOT/root['path'])
        need(not root_files.intersection(names),'nonoverlapping selected roots')
        root_files.update(names)
        need(len(names)==root['file_count'] and sum(index[n]['bytes']for n in names)==root['bytes'],'root member count/bytes')
        raw=(json.dumps({n:index[n]for n in names},indent=2,sort_keys=True)+'\n').encode()
        need(hashlib.sha256(raw).hexdigest()==root['canonical_member_index_sha256'],'exact root canonical membership')
    need(root_files==set(index) and len(closure['roots'])==39,'complete selected membership')
    fields=('dev','ino','mode','nlink','size','mtime_ns','ctime_ns')
    for path,row in index.items():
        ref=bind(path,row['sha256'],row['bytes'])
        need(dict(zip(fields,CHECKED[str(ROOT/path)]['identity']))==identities[path],'payload identity remains unchanged')
    bases={}
    for row in closure['base_packets']:bases.update(load(row['path'],row['sha256'])['files'])
    for suffix in ('.log','.stderr'):
        path='verification/cloud/evidence/native-explicit-e7-source-capture-v2'+suffix
        need(path in bases,'failed capture sibling log retained in base')
        bind(path,bases[path]['sha256'],bases[path]['bytes'])
    for path in sorted(OUT.iterdir()):need(path.is_file(),'finite review files');bind(path)
    document=bind(C/'NATIVE_EXPLICIT_E7_LITERAL_SOURCE_CLOSURE_INDEPENDENT_REVIEW_V1.md')
    supplement=save(OUT/'packet-membership-and-history-checks.json',dict(
        schema='native_explicit_e7_independent_membership_history_v1',
        exact_payload_roots=39,exact_payload_files=78,all_payload_seven_identity_fields_match=True,
        all_selected_root_membership_hashes_match=True,failed_capture_V2_sibling_logs_rehashed=True,
        failed_capture_V2_partial_sources_read=False,actual_staging_or_commit_performed=False,
        proof_acceptance=False,full_port_complete=False))
    for path,row in list(CHECKED.items()):bind(path,row['sha256'],row['bytes'])
    record=dict(schema='native_explicit_e7_literal_source_closure_independent_source_review_v1',
        reviewer='/root/native_transport_route_recovery',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        status='literal_retained_source_closure_review_passed_pending_root_acceptance',
        author_manifest=bind(PACK/'manifest.json','726fa2aa1bb3b911365c45b6b2f38ec6eb54f507a240bfe94bc3e51dbafaad2a'),
        author_closure=bind(PACK/'closure.json'),author_file_index=bind(PACK/'files.json'),
        frontier=bind(E/'native-explicit-e7-source-design-v18/source-frontier.json','2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5'),
        document=document,source_checks=bind(OUT/'source-checks.json'),adversarial_checks=bind(OUT/'adversarial-results-v2.json'),
        exact_tool_results=bind(OUT/'exact-tool-results.json'),packet_membership_and_history=supplement,
        checked_files={p:r['sha256']for p,r in CHECKED.items()},checked_inputs=len(CHECKED),
        source_closure_review_passed=True,blocking_findings=[],
        recommended_root_action='Accept only literal source-header closure under the frozen models; keep every actual parser/resolver/compiled/provider/environment/IR/native/kernel and definition-level correspondence gate open.',
        author_pins_verified=4939,source_nodes=2961,project_nodes=536,distribution_nodes=2424,external_roots=1,
        ordered_edges=14263,root_reachable_nodes=2961,acyclic=True,meta_fixedpoint_true=2447,meta_fixedpoint_false=514,
        retained_headers_reparsed=2961,full_private_IR_companion_models_checked=2960,
        all_actual_provider_companion_fields_null=True,strict_primitive_type_companion_checks=True,
        source_model_anchors_checked=10,independent_pure_cases=185,positive_cases=34,refusal_cases=151,
        bounded_single_member_gzip_metadata_only=True,failed_capture_V2_preserved_and_unused=True,
        failed_portable_freeze_history_preserved=True,failed_adversarial_V1_harness_preserved=True,
        frozen_E3_E6_controls_unchanged=True,public_plus_all_guard_separate_and_preserved=True,
        loader_absent_ir_sig_does_not_satisfy_required_pair=True,
        actual_Lean_parser_or_resolver_correspondence_complete=False,
        compiled_ModuleData_header_import_correspondence_complete=False,
        compiled_metadata_or_provider_closure_complete=False,actual_environment_correspondence_complete=False,
        definition_level_semantic_correspondence_complete=False,actual_compiler_loader_kernel_or_runtime_execution=False,
        original_paths_tools_providers_artifacts_processes_resources_locks_or_archive_payloads_accessed=False,
        actual_staging_or_commit_performed=False,execution_authorization=False,
        proof_acceptance=False,runtime_acceptance=False,resource_acceptance=False,full_port_complete=False)
    candidate=save(C/'native-explicit-e7-literal-source-closure-independent-source-review-v1.json',record)
    files={}
    for path in [ROOT/candidate['path'],ROOT/document['path'],*sorted(OUT.iterdir())]:
        ref=bind(path);files[ref['path']]=dict(bytes=ref['bytes'],sha256=ref['sha256'])
    manifest=save(OUT/'manifest.json',dict(schema='native_explicit_e7_independent_review_manifest_v1',
        files=files,paths_relative_to='repository_root',source_only=True,proof_acceptance=False,full_port_complete=False))
    freeze=save(OUT/'freeze.json',dict(schema='native_explicit_e7_independent_review_freeze_v1',
        report=candidate,manifest=manifest,source_only=True,execution_authorization=False,
        proof_acceptance=False,full_port_complete=False))
    print(json.dumps(dict(report=candidate['sha256'],manifest=manifest['sha256'],freeze=freeze['sha256'],
        checked_inputs=record['checked_inputs'],source_nodes=2961,ordered_edges=14263,pure_cases=185,
        source_closure_review_passed=True,actual_acceptance=False,full_port_complete=False)))

if __name__=='__main__':main()
