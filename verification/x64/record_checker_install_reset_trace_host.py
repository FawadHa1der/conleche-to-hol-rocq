#!/usr/bin/env python3
"""Review or record the already successful native5556 audit on this host.
No proof process, Docker operation, promotion, staging or commit is performed.
"""
import argparse,hashlib,json,os
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def digest(path):
    with path.open('rb')as stream:return hashlib.file_digest(stream,'sha256').hexdigest()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proposal',type=Path,required=True)
    modes=parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--review-only',action='store_true');modes.add_argument('--record',action='store_true')
    args=parser.parse_args();proposal=json.loads(args.proposal.read_text())
    assert proposal['status']=='prepared host-only record; not executed'
    assert proposal['helper_sha256']==digest(Path(__file__))
    for path,expected in proposal['frozen_inputs'].items():assert digest(Path(path))==expected,path
    for path,expected in proposal['baseline'].items():
        target=ROOT/path
        assert (digest(target)if target.exists()else None)==expected,path
    checkpoint=ROOT/proposal['checkpoint_path'];assert not checkpoint.exists(),'no checkpoint overwrite'
    receipt_path=Path(proposal['record_receipt_path']);assert not receipt_path.exists(),'no recording receipt overwrite'
    raw=json.loads(Path(proposal['raw_receipt']).read_text());candidate=json.loads(Path(proposal['candidate_manifest']).read_text())
    audit=raw['audit'];assert not raw['audit_pending'] and not raw['full_port_complete']
    assert audit['exit_code']==0 and audit['resource_stop']is None and audit['monitor_error']is None and audit['all_four_assumption_categories_empty']
    assert raw['preserved_pending_candidate_manifest_sha256']==digest(Path(proposal['candidate_manifest']))
    for key,value in candidate.items():
        if key not in ['audit_pending','supplemental_files']:assert raw[key]==value,key
    for path,expected in raw['files'].items():assert digest(ROOT/path)==expected,path
    combined={**raw['dependencies'],**raw['targets']};seen=set()
    assert len(combined)==5556 and len(raw['targets'])==7 and raw['imported_module_count']==0
    assert len(raw['canonical_object_stores'])==10
    for store,count in zip(raw['canonical_object_stores'],[5377,120,1,8,8,8,8,11,8,7]):
        assert len(store['pairs'])==count and not seen.intersection(store['pairs'])
        seen.update(store['pairs'])
        for name,pair in store['pairs'].items():
            assert pair==combined[name]
            for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
                assert digest(Path(store['directory'])/(name+ext))==pair[key],(name,ext)
    assert seen==set(combined)
    for path,value in proposal['outputs'].items():assert digest(Path(value['prepared_path']))==value['sha256'],path
    final=json.loads(Path(proposal['outputs'][proposal['checkpoint_path']]['prepared_path']).read_text())
    assert final['canonical_object_stores']==raw['canonical_object_stores']
    assert final['native_checked_object_roots']==raw['native_checked_object_roots']
    assert 'canonical_object_root' not in final and final['final_recursive_audit_required'] is True
    changed=set(proposal['checkpoint_changed_fields'])
    assert {k for k in set(raw)|set(final)if raw.get(k)!=final.get(k)}==changed
    for key,value in raw.items():
        if key not in changed:assert final[key]==value,key
    assert final['native_raw_receipt_sha256']==digest(Path(proposal['raw_receipt']))
    assert all(final['supplemental_files'][k]==v for k,v in raw['supplemental_files'].items())
    assert final['recording']['global_baseline']=={p:proposal['baseline'][p]for p in ['verification/RESULTS.json','verification/STATUS.md']}
    for path,expected in proposal['expected_current_non_global_files'].items():
        source=Path(proposal['outputs'][path]['prepared_path'])if path in proposal['outputs']else ROOT/path
        assert digest(source)==expected,path
    results=json.loads(Path(proposal['outputs']['verification/RESULTS.json']['prepared_path']).read_text());assert results['full_port_complete']is False
    assert results['current_checked_boundaries']['x64_literal_checker']==proposal['checkpoint_path'].removeprefix('verification/')
    assert all(results['latest_source_sha256'][p]==h for p,h in proposal['expected_current_non_global_files'].items())
    oldresults=json.loads((ROOT/'verification/RESULTS.json').read_text())
    for key,value in oldresults.items():
        if key not in ['recorded_utc','latest_source_sha256','latest_checks','current_checked_boundaries']:assert results[key]==value,key
    for path,value in oldresults['latest_source_sha256'].items():
        if path not in proposal['expected_current_non_global_files']:assert results['latest_source_sha256'][path]==value,path
    for key,value in oldresults['latest_checks'].items():
        if key!='x64_literal_front_expression':assert results['latest_checks'][key]==value,key
    for key,value in oldresults['current_checked_boundaries'].items():
        if key!='x64_literal_checker':assert results['current_checked_boundaries'][key]==value,key
    if args.review_only:
        print('HOST5556_RECORD_REVIEW_ONLY_PASS; no output or shared metadata changed');return
    for path in proposal['write_order']:
        value=proposal['outputs'][path];target=ROOT/path
        if target.exists()and digest(target)==value['sha256']:continue
        target.parent.mkdir(parents=True,exist_ok=True)
        temporary=target.with_name(target.name+'.native5556-record-tmp');assert not temporary.exists()
        with temporary.open('xb')as output:
            output.write(Path(value['prepared_path']).read_bytes());output.flush();os.fsync(output.fileno())
        os.replace(temporary,target)
    assert all(digest(ROOT/path)==value['sha256']for path,value in proposal['outputs'].items())
    receipt={'status':'recorded exact reviewed native5556 outputs directly on host','proposal_sha256':digest(args.proposal),'helper_sha256':digest(Path(__file__)),'raw_receipt_sha256':digest(Path(proposal['raw_receipt'])),'output_sha256':{p:v['sha256']for p,v in proposal['outputs'].items()},'full_port_complete':False,'Docker_operations':0,'proof_launches':0,'git_operations':0}
    with receipt_path.open('x')as output:output.write(json.dumps(receipt,indent=2)+'\n')
    print('HOST5556_RECORDED',len(proposal['outputs']),'exact outputs; no Docker, proof or Git operation')
if __name__=='__main__':main()
