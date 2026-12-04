#!/usr/bin/env python3
"""Independent source/metadata review only; never run a proof command."""
import ast
import copy
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import tarfile

sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
CLOUD=ROOT/'verification/cloud'
FROZEN=CLOUD/'evidence/pool-alloc0-selector-repair-v4'

def need(ok,message):
    if not ok:raise RuntimeError(message)
def sha(path):
    with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(path):return json.loads(Path(path).read_bytes())
def write(path,value):
    with Path(path).open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

def main():
    manifest_path=FROZEN/'manifest.json'
    need(sha(manifest_path)=='4e2b5d723b054a76fa5e5d87726648413a939c584fa51a52e87c93983c80f661','candidate manifest changed')
    manifest=read(manifest_path)
    for p,h in manifest['files'].items():need(sha(ROOT/p)==h,'frozen candidate member changed: '+p)
    before_path=FROZEN/'AguaLArenaPoolAlloc0.v3.v';after_path=FROZEN/'AguaLArenaPoolAlloc0.v4.v';current=ROOT/'rocq/AguaLArenaPoolAlloc0.v'
    need(sha(before_path)=='445cf5bc476078562115931143285404cf6cb22487a707e84377569941506268','wrong before source')
    need(sha(after_path)==sha(current)=='16eca8f2566c7702453ce4531684f68e34dfec2a1878d066015f5875508d1be2','wrong after source')
    before=before_path.read_text();after=after_path.read_text()
    addition='   change(evalBin BShr(poolTop(heap s))(W 40))with(poolTier(poolTop(heap s)))in Run.\n   change(eqb(poolTier(poolTop(heap s)))(W 0))with(alloc0Low(poolTop(heap s)))in Run.\n   rewrite Low in Run;cbn[bind]in Run.\n'
    need(after.count(addition)==2 and after.replace(addition,'')==before,'not exactly the two normalization additions')
    for q in ['poolTop(heap s)','poolSavedTop(heap s)']:
        anchor=addition+'   change(evalBin BAdd('+q+')length)with(add('+q+')length)in Run.'
        need(after.count(anchor)==1,'wrong normalization insertion location')
    proofs=re.compile(r'\bProof\.(.*?)\bQed\.',re.S);bp=proofs.findall(before);ap=proofs.findall(after)
    need(len(bp)==len(ap)==6 and [i for i,(a,b) in enumerate(zip(bp,ap),1) if a!=b]==[2],'unexpected proof-body difference')
    outside=proofs.sub('Proof. <body> Qed.',before)
    need(outside==proofs.sub('Proof. <body> Qed.',after),'nonproof bytes changed')
    statement_re=re.compile(r'^(?:Theorem|Lemma)\s+(\w+)\b(.*?)\bProof\.',re.M|re.S)
    statements=statement_re.findall(before);need(len(statements)==6 and statements==statement_re.findall(after),'statement changed')
    deps_path=CLOUD/'rocq_dependencies.py';need(sha(deps_path)=='e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c','dependency parser changed')
    spec=importlib.util.spec_from_file_location('independent_pinned_deps',deps_path);deps=importlib.util.module_from_spec(spec);spec.loader.exec_module(deps)
    need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b',deps.uncomment(after)),'unsafe declaration')
    plans={};source_hashes={};plan_rows={}
    for stem,count,edges,target in [('pool-copy0-facts',589,5379,'AguaLArenaPoolCopy0Facts'),('pool-copy0-string-query',623,5700,'AguaLArenaPoolCopy0StringQuery')]:
        pp=CLOUD/(stem+'-linux-dependencies-v4.json');sp=CLOUD/(stem+'-linux-source-pins-v4.json')
        old=read(CLOUD/(stem+'-linux-dependencies-v3.json'));plan=read(pp);pins=read(sp)
        expected=copy.deepcopy(old);expected['modules']['AguaLArenaPoolAlloc0']['sha256']=sha(current)
        need(plan==expected,'more than Alloc0 source pin changed')
        need(plan['module_count']==len(plan['modules'])==len(plan['order'])==count and len(set(plan['order']))==count,'invalid closure size/order')
        need(plan['targets']==[target] and set(plan['order'])==set(plan['modules']),'wrong targets/order')
        need(pins=={n:r['sha256'] for n,r in plan['modules'].items()},'incomplete pins')
        need(sum(len(r['imports']) for r in plan['modules'].values())==edges,'wrong edge count')
        seen=set()
        for n in plan['order']:
            row=plan['modules'][n];p=(ROOT/row['path']).resolve(strict=True)
            need(p.is_relative_to(ROOT) or p.is_relative_to(Path('/workspace/.proof-native/linux-generated')),'source outside roots')
            need(sha(p)==row['sha256'] and deps.imports(p)==row['imports'],'source/import mismatch: '+n)
            need(set(row['imports'])<=seen,'non-topological or missing prerequisite');seen.add(n);source_hashes[str(p)]=row['sha256']
        reached=set()
        def visit(n):
            if n not in reached:
                reached.add(n)
                for d in plan['modules'][n]['imports']:visit(d)
        visit(target);need(reached==seen,'extra unreachable module')
        plans[stem]={'plan_sha256':sha(pp),'pins_sha256':sha(sp),'modules':count,'edges':edges,'only_source_row_changed':'AguaLArenaPoolAlloc0','all_sources_imports_pins_topology_reachability_verified':True};plan_rows[stem]=plan
    need(all(plan_rows['pool-copy0-string-query']['modules'][n]==r for n,r in plan_rows['pool-copy0-facts']['modules'].items()),'589 not exact submap of623')
    failure_path=CLOUD/'evidence/pool-copy0-facts-failure-v3/manifest.json'
    need(sha(failure_path)=='1c21bde99107e7da3a65ff3991a209be2cdcdc978d585a54de5aa0d6d47d1b21','failure manifest changed')
    failure=read(failure_path);archive=ROOT/failure['archive']
    need(sha(archive)==failure['archive_sha256']=='0f49f2b7ffd41627241c3ce400aa8934e513eb3256dbbd9486c7049fb205d19c','failure archive changed')
    archive_files=set();archive_dirs=set();failure_log=None
    with tarfile.open(archive,'r:gz') as tar:
        for m in tar:
            need(m.name not in archive_files and m.name not in archive_dirs,'duplicate archive member')
            if m.isdir():archive_dirs.add(m.name);continue
            need(m.isfile() and m.name in failure['files'],'unexpected archive member')
            with tar.extractfile(m) as f:
                raw=f.read() if failure['files'][m.name]['sha256']==failure['failure_log_sha256'] else None
                actual=hashlib.sha256(raw).hexdigest() if raw is not None else hashlib.file_digest(f,'sha256').hexdigest()
            need(actual==failure['files'][m.name]['sha256'] and m.size==failure['files'][m.name]['bytes'],'archive byte mismatch')
            if raw is not None:failure_log=raw.decode()
            archive_files.add(m.name)
    need(archive_files==set(failure['files']) and len(archive_dirs)==failure['directory_count'],'incomplete archive')
    need('line 81' in failure_log and 'No primitive equality found' in failure_log,'different actual failure')
    old_live=Path(failure['failed_build'])/'AguaLArenaPoolAlloc0.v'
    need(sha(old_live)==sha(before_path)==failure['source_before_sha256'],'old failed source differs')
    need(failure['files']['build/AguaLArenaPoolAlloc0.v']['sha256']==sha(before_path),'archive omitted original source')
    candidate_path=CLOUD/'pool-copy0-facts-launch-candidate-v4.json';candidate=read(candidate_path)
    need(sha(candidate_path)=='0ceea3948d95f691e17326e28552b9acca839a02626043100e2e6e9ddee88171','launch changed')
    sys.path.insert(0,str(CLOUD));import review_rocq_extension_v3 as review
    need(review.sha(CLOUD/'review_rocq_extension_v3.py')=='35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281','review parser changed')
    parsed=review.parse_launch_argv(candidate['command_argv'],True)
    profile={'compile_seconds':300,'compile_rss_gib':4,'audit_seconds':3600,'audit_rss_gib':4,'reserve_gib':7}
    need(all(parsed[k]==v for k,v in profile.items()),'policy changed')
    need(candidate['driver_sha256']==review.sha(CLOUD/'rocq_extend_partial_v3.py')=='0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417','driver changed')
    need(candidate['plan_sha256']==sha(parsed['plan']) and candidate['source_pins_sha256']==sha(parsed['source_pins']),'launch pins differ')
    origin=Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
    need(Path(parsed['partial_result'])==origin/'partial-result.json','wrong reuse origin')
    need(candidate['partial_certificate_sha256']==parsed['partial_result_sha256']==sha(origin/'partial-result.json')=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3','origin result changed')
    need(sha(origin/'origin-info.json')=='cce66a5a521788fa0922ac36d5a3d876024989561187b724c34d35a212f2223e','origin metadata changed')
    reused=review.full.select_reuse(read(origin/'origin-info.json')['modules'],plan_rows['pool-copy0-facts'])
    fresh=[n for n in plan_rows['pool-copy0-facts']['order'] if n not in reused]
    need(len(reused)==577 and len(fresh)==12 and fresh==candidate['fresh_compile_modules'],'reuse split changed')
    need(all(review.partial.compile_policy(n,plan_rows['pool-copy0-facts']['modules'][n]['sha256'])==review.partial.runner_policy(300,4*1024**3) for n in fresh),'unexpected compile exception')
    need(not Path(parsed['build']).exists() and not Path(parsed['build']).is_symlink(),'retry destination not fresh')
    upstream=Path('/workspace/upstream-con-agua/ConAgua/Arena/Promote.lean')
    need(sha(upstream)=='74ff2b90042c8274919f974e982e9167be57abe9e74c362355f852484f7367bd','upstream changed')
    for p,h in manifest['files'].items():need(sha(ROOT/p)==h,'candidate changed during review')
    for p,h in source_hashes.items():need(sha(p)==h,'source changed during review')
    report={'schema':'pool_alloc0_selector_repair_independent_source_review_v4','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'/root/toolchain','status':'source_and_metadata_review_passed_pending_ordinary_elaboration_and_actual_kernel','source_review_pass':True,'review_script_sha256':sha(__file__),'freeze_sha256':sha(manifest_path),'source_before_sha256':sha(before_path),'source_after_sha256':sha(after_path),'exact_two_symmetric_three_line_insertions':True,'only_changed_proof':'pool_alloc0_success','statement_count':6,'statement_headers_byte_identical':True,'all_nonproof_bytes_byte_identical':True,'nonproof_bytes_sha256':hashlib.sha256(outside.encode()).hexdigest(),'statements_sha256':{name:hashlib.sha256((name+body).encode()).hexdigest() for name,body in statements},'mathematical_review':'The exact upstream allocator tests saved local t twice. No operation before its second test changes t or the heap. Each new change tactic refolds that already-existing test via unchanged poolTier/alloc0Low definitions, then rewrites the prior Low=true/false branch equation. This exposes the selected store before its bound split; neither selector nor store behavior is replaced or assumed. The initial premises, successful-invocation implication, literal Fn1312 equality and all six conclusions are unchanged.','upstream':{'path':str(upstream),'sha256':sha(upstream),'lines':'95-102 poolAlloc0'},'plans':plans,'new589_exact_submap_of623':True,'failure_manifest_sha256':sha(failure_path),'failure_archive_sha256':sha(archive),'archive_files_rehashed':len(archive_files),'archive_directories':len(archive_dirs),'archived_and_live_failed_source_matches_before':True,'launch_candidate_sha256':sha(candidate_path),'frozen35c_parser_passed':True,'original_partial583_only_origin':True,'expected_reuse':577,'expected_compile':12,'fixed_resource_profile':profile,'fresh_destination_absent_at_review':True,'runtime_review_limit':'No complete origin object/toolchain inventory replay and no compiler/kernel was run; immutable driver must revalidate lineage and live resource admission at launch. Source clearance is not proof acceptance or execution authorization.','source_files_modified':False,'compiler_executed':False,'kernel_executed':False,'proof_lock_acquired':False,'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False}
    dest=CLOUD/'pool-alloc0-selector-repair-independent-source-review-v4.json';write(dest,report)
    print(json.dumps({'report':str(dest.relative_to(ROOT)),'sha256':sha(dest),'source_review_pass':True,'archive_files':len(archive_files)},indent=2))

if __name__=='__main__':main()
