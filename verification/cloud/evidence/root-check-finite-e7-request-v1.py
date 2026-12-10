"""Root-selected finite source request checker. Never captures source leaves.
Every invocation supplies exact request/helper/manifest digests and finite bounds.
No dynamic next frontier is selected or authorized by this program.
"""
from pathlib import Path
import datetime, hashlib, json, re, sys, zlib
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
checked={}
def raw(p,h=None):
    p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest()
    assert h is None or s==h,str(p)
    checked[str(p)]=s;return b
def doc(p,h=None):return json.loads(raw(p,h))
def main():
    assert len(sys.argv)==7,'version, request SHA, helper SHA, manifest SHA, file count, byte count required'
    ver=int(sys.argv[1]);rh,hh,mh=sys.argv[2:5];count,total=map(int,sys.argv[5:])
    assert ver>=8 and count>0 and total>0 and all(re.fullmatch('[0-9a-f]{64}',h)for h in [rh,hh,mh])
    p=C/f'native-explicit-e7-source-acquisition-request-v{ver}.json';q=doc(p,rh)
    oldp=C/f'native-explicit-e7-source-acquisition-request-v{ver-1}.json';oldq=doc(oldp)
    prev=C/f'native-explicit-e7-source-acquisition-root-clearance-v{ver-1}.json';before=doc(prev)
    assert before['request']=={'path':str(oldp),'sha256':checked[str(oldp)]}
    hp=C/f'evidence/capture-native-explicit-e7-source-v{ver}.py';new=raw(hp,hh).decode()
    old=raw(before['helper']['path'],before['helper']['sha256']).decode()
    expected=old.replace(f'v{ver-1}',f'v{ver}').replace(checked[str(oldp)],rh)
    expected=re.sub(r'\b'+str(before['file_count'])+r'\b',str(count),expected)
    expected=re.sub(r'\b'+str(before['total_bytes'])+r'\b',str(total),expected)
    assert new==expected,'helper changed beyond exact generation/hash/count/size substitutions'
    refs={k:doc(q[k]['path'],q[k]['sha256'])for k in ['input_pin_ledger','selected_inventory_rows','proposal','stopped_frontier']}
    doc(Path(q['proposal']['path']).parent/'acquisition-request-manifest.json',mh)
    z=zlib.decompressobj(31);decoded=z.decompress(raw(q['inventory']['path'],q['inventory']['sha256']),67108865)
    assert len(decoded)<67108864 and z.eof and not z.unused_data and not z.unconsumed_tail
    inventory=json.loads(decoded);rows=q['files']
    assert len(rows)==count and sum(r['bytes']for r in rows)==total and len({r['module']for r in rows})==count
    assert {r['module']for r in rows}==set(refs['stopped_frontier']['missing_source_names'])and not refs['stopped_frontier']['parser_blockers']
    assert q['recorded_source_root']=='/workspace/.proof-native/native-tools/lean/lean-4.37.0-nightly-2026-10-20-linux/src/lean/'
    for r in rows:
        rel=r['module'].replace('.','/')+'.lean'
        assert r['relative_source']==rel and r['destination_relative']=='sources/nightly/'+rel and r['original_absolute_path']==q['recorded_source_root']+rel
        assert '..'not in Path(rel).parts and not Path(rel).is_absolute()
        assert r['inventory_key']=='lean-4.37.0-nightly-2026-10-20-linux/src/lean/'+rel
        v=inventory[r['inventory_key']]
        assert v==refs['selected_inventory_rows'][r['inventory_key']]and v['size']==r['bytes']and v['sha256']==r['sha256']
    prior=set()
    for version in [1,*range(3,ver)]:
        old=doc(C/f'native-explicit-e7-source-acquisition-request-v{version}.json')
        prior.update(r['original_absolute_path']for r in old['files'])
        result=doc(C/f'evidence/native-explicit-e7-source-capture-v{version}/result.json')
        assert result['status']=='all_exact_source_leaves_copied_and_rehashed'and result['all_source_bytes_and_identities_unchanged']is True
        doc(C/f'evidence/native-explicit-e7-source-capture-v{version}/manifest.json')
    assert prior.isdisjoint(r['original_absolute_path']for r in rows)
    doc(C/'evidence/native-explicit-e7-source-capture-v2/failure-preservation-manifest.json','291a212d758d0530411d0fb8e008148c967f070ed62779bb0929971c37bfcc5c')
    raw(Path(__file__).absolute())
    keys=['required_diagnostics','seven_identity_fields_remain_strict','all_source_selection_and_guard_criteria_unchanged',
        'exact_buffer_helper_dispatch_required','source_only_capture_authorized','no_dynamic_frontier_extension_authorized',
        'prior_failed_capture_preserved_not_resumed','prior_failure_cause_not_reconstructed','actual_sources_or_providers_observed_by_root',
        'not_a_new_proof_or_archive_job','proof_acceptance','runtime_acceptance','full_port_complete']
    v={k:before[k]for k in keys}
    v.update(schema=f'native_explicit_e7_source_acquisition_root_clearance_v{ver}',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        request={'path':str(p),'sha256':rh},helper={'path':str(hp),'sha256':hh},destination=q['fresh_destination'],file_count=count,total_bytes=total,
        checked_files=checked,required_capture_contract=q['capture_contract'],exact_selected_inventory_rows_independently_verified=True,
        prior_successful_leaf_count=len(prior),prior_leaf_requests_disjoint_and_preserved=True,single_member_inventory_decoded_bytes=len(decoded),
        full_helper_byte_equivalence_after_only_generation_hash_count_size_substitutions=True,
        root_selected_exact_arguments=sys.argv[1:],root_checker_authors_no_future_request_and_captures_no_source=True)
    out=C/f'native-explicit-e7-source-acquisition-root-clearance-v{ver}.json'
    with out.open('x')as f:json.dump(v,f,sort_keys=True,indent=2);f.write('\n')
    print(json.dumps({'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'refs':len(checked),'files':count,'bytes':total}))
if __name__=='__main__':main()
