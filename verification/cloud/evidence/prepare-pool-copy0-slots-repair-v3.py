#!/usr/bin/env python3
"""Source-only bundled namespace repair; immutable v1/v2 evidence retained."""
import ast
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
CLOUD=ROOT/'verification/cloud'
BUILD=Path('/workspace/.proof-native/linux-pool-copy0-facts-v1')
DEST=CLOUD/'evidence/pool-copy0-slots-repair-v3'
NAMES=['AguaLArenaPoolGrow0','AguaLArenaPoolAlloc0','AguaLArenaPoolCopy0Loop','AguaLArenaPoolCopy0Memory']

def sha(path):
    with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def need(ok,message):
    if not ok:raise RuntimeError(message)
def read(path):return json.loads(Path(path).read_bytes())
def write(path,value):
    with Path(path).open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

def main():
    failure=CLOUD/'evidence/pool-copy0-facts-failure-v1/manifest.json'
    need(sha(failure)=='eca3ea382606cd46c27449a2af8b63523a0be3dcd1831d78a29863d26908b873','failure preservation changed')
    archived=read(failure);need(sha(ROOT/archived['archive'])==archived['archive_sha256'],'failure archive changed')
    v2=CLOUD/'evidence/pool-grow0-import-repair-v2/manifest.json'
    need(sha(v2)=='36aeb5e23fe1c8f3983de2fb87331500fa2678942d8a4f1236dac58727332dcd','unexecuted v2 freeze changed')
    for p,h in read(v2)['files'].items():need(sha(ROOT/p)==h,'unexecuted v2 file changed: '+p)
    old589=CLOUD/'pool-copy0-facts-linux-dependencies-v1.json'
    old623=CLOUD/'pool-copy0-string-query-linux-dependencies-v1.json'
    need(sha(old589)=='4da4b33af509ff2837ee84db2be22ce08ea1b8c2886b88be35b8a838a7996906','old589 changed')
    need(sha(old623)=='72b4b1f71d5d0ab104478b2b70ae73905946055cc89cc515d01212a2b520359e','old623 changed')
    deps_path=CLOUD/'rocq_dependencies.py';need(sha(deps_path)=='e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c','parser changed')
    spec=importlib.util.spec_from_file_location('pinned_source_deps',deps_path);deps=importlib.util.module_from_spec(spec);spec.loader.exec_module(deps)
    oldplan=read(old589);changes={};snapshots={};diffs=[]
    for n in NAMES:
        old=BUILD/(n+'.v');current=ROOT/'rocq'/(n+'.v')
        need(sha(old)==oldplan['modules'][n]['sha256'],'old source mismatch: '+n)
        before=old.read_bytes();after=current.read_bytes()
        need(before.count(b'AguaLArenaMemory ')==2,'unexpected original memory imports: '+n)
        need(after==before.replace(b'AguaLArenaMemory ',b'AguaLArenaMemory AguaLArenaSlots '),'non-import edit: '+n)
        body=before.split(('Module '+n+'.').encode(),1)[1]
        need(body==after.split(('Module '+n+'.').encode(),1)[1],'module body changed: '+n)
        changes[n]={'before_sha256':sha(old),'after_sha256':sha(current),'identical_module_body_sha256':hashlib.sha256(body).hexdigest(),'proofs_and_definitions_and_statements_byte_identical':True}
        snapshots[n+'.v1.v']=before;snapshots[n+'.v3.v']=after
        diffs.extend(difflib.unified_diff(before.decode().splitlines(True),after.decode().splitlines(True),fromfile=n+'.v1',tofile=n+'.v3'))
    query=ROOT/'rocq/AguaLArenaPoolCopy0StringQuery.v'
    need(sha(query)=='414969e1f3ad75be802fa4832d29cdc9c4ac481931479dc0e6a9e586688d4a99','query source changed')
    snapshots[query.name]=query.read_bytes()
    DEST.mkdir(exist_ok=False);files=[Path(__file__)]
    for name,content in snapshots.items():
        p=DEST/name
        with p.open('xb') as f:f.write(content)
        files.append(p)
    diff=DEST/'source.diff'
    with diff.open('x') as f:f.write(''.join(diffs))
    files.append(diff);plans={}
    for stem,target,count,oldpath in [('pool-copy0-facts','AguaLArenaPoolCopy0Facts',589,old589),('pool-copy0-string-query','AguaLArenaPoolCopy0StringQuery',623,old623)]:
        old=read(oldpath);p=deps.plan([target],extra_roots=[Path('/workspace/.proof-native/linux-generated')])
        need(p['module_count']==len(p['modules'])==len(p['order'])==count,'wrong module count')
        need(set(p['order'])==set(p['modules'])==set(old['modules']),'module set changed')
        seen=set()
        for n in p['order']:
            row=p['modules'][n];source=(ROOT/row['path']).resolve(strict=True)
            need(source.is_relative_to(ROOT) or source.is_relative_to(Path('/workspace/.proof-native/linux-generated')),'unpermitted source')
            need(sha(source)==row['sha256'] and deps.imports(source)==row['imports'],'source/import mismatch')
            need(set(row['imports'])<=seen,'not topological');seen.add(n)
            if n in NAMES:need(set(row['imports'])==set(old['modules'][n]['imports'])|{'AguaLArenaSlots'} and row['sha256']==changes[n]['after_sha256'],'wrong changed row')
            else:need(row==old['modules'][n],'other source changed: '+n)
        pp=CLOUD/(stem+'-linux-dependencies-v3.json');sp=CLOUD/(stem+'-linux-source-pins-v3.json')
        write(pp,p);write(sp,{n:r['sha256'] for n,r in p['modules'].items()});files.extend([pp,sp])
        plans[stem]={'path':str(pp.relative_to(ROOT)),'sha256':sha(pp),'pins_path':str(sp.relative_to(ROOT)),'pins_sha256':sha(sp),'modules':count,'edges':sum(len(r['imports']) for r in p['modules'].values())}
    origin=Path('/workspace/.proof-native/linux-push-writer-partial583-v1');cert='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
    need(sha(origin/'partial-result.json')==cert and sha(origin/'origin-info.json')=='cce66a5a521788fa0922ac36d5a3d876024989561187b724c34d35a212f2223e','origin changed')
    need(sha(CLOUD/'rocq_extend.py')=='d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa','selector changed')
    selector=next(n for n in ast.parse((CLOUD/'rocq_extend.py').read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='select_reuse')
    ns={'validate_plan':lambda p:(p['order'],p['modules'],p['targets'])};exec(compile(ast.Module(body=[selector],type_ignores=[]),'<pinned-selector>','exec'),ns)
    p=read(ROOT/plans['pool-copy0-facts']['path']);reuse=ns['select_reuse'](read(origin/'origin-info.json')['modules'],p);fresh=[n for n in p['order'] if n not in reuse]
    need(len(reuse)==577 and len(fresh)==12,'reuse split changed')
    prior=CLOUD/'pool-copy0-facts-root-launch-plan-v1.json';need(sha(prior)=='290f4d18b0e4ad1a3baf63486c1e0bfb9f7ae8fc7375b531c8f2be1503bb8e09','root launch changed')
    original=read(prior);argv=list(original['command_argv'])
    for flag,value in [('--plan',str(ROOT/plans['pool-copy0-facts']['path'])),('--source-pins',str(ROOT/plans['pool-copy0-facts']['pins_path'])),('--build','/workspace/.proof-native/linux-pool-copy0-facts-v3')]:argv[argv.index(flag)+1]=value
    need(not Path(argv[argv.index('--build')+1]).exists(),'destination exists')
    candidate={'schema':'pool_copy0_slots_repair_launch_candidate_v3','status':'prepared_for_root_review_not_execution','command_argv':argv,'driver_sha256':original['driver_sha256'],'plan_sha256':plans['pool-copy0-facts']['sha256'],'source_pins_sha256':plans['pool-copy0-facts']['pins_sha256'],'partial_certificate_sha256':cert,'source_modules':589,'expected_reuse':577,'expected_compile':12,'fresh_compile_modules':fresh,'prior_root_launch_sha256':sha(prior),'failure_preservation_sha256':sha(failure),'limits_unchanged':True,'launcher_environment':{'PYTHONDONTWRITEBYTECODE':'1'},'actual_job_started':False,'proof_acceptance':False,'full_port_complete':False}
    cp=CLOUD/'pool-copy0-facts-launch-candidate-v3.json';write(cp,candidate);files.append(cp)
    sys.path.insert(0,str(CLOUD));import review_rocq_extension_v3 as reviewer
    need(reviewer.sha(CLOUD/'review_rocq_extension_v3.py')=='35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281','reviewed launch parser changed')
    parsed=reviewer.parse_launch_argv(argv,True)
    limits={'compile_seconds':300,'compile_rss_gib':4,'audit_seconds':3600,'audit_rss_gib':4,'reserve_gib':7}
    need(all(parsed[k]==v for k,v in limits.items()),'resource profile changed')
    for k in ['driver_sha256','plan_sha256','source_pins_sha256','partial_certificate_sha256']:reviewer.anchor(candidate[k])
    report={'schema':'pool_copy0_slots_repair_source_v3','status':'frozen_for_independent_import_diff_and623_source_review','changes':changes,'edit_scope':'Only two explicit Slots import additions in each of four modules. All definitions, theorem statements and proof bodies byte-identical.','reason':'Actual Grow0 failure proves unqualified zero_unsigned unavailable. Same defining-module omission independently found at existing one_unsigned/zero_unsigned use sites in allocator, loop and memory proofs before retry.','plans':plans,'failure_manifest_sha256':sha(failure),'failure_archive_sha256':archived['archive_sha256'],'preserved_unexecuted_v2_manifest_sha256':sha(v2),'query_source_sha256':sha(query),'query_original_freeze_sha256':'27eed909e141b2d4328a28abcb220627ffa1dbf5a960430f9821711b55b75f3c','launch_candidate_sha256':sha(cp),'frozen35c_launch_parser_passed':True,'fixed_resource_profile':limits,'compiler_executed':False,'kernel_executed':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False}
    rp=CLOUD/'pool-copy0-slots-repair-source-v3.json';write(rp,report);files.append(rp)
    write(DEST/'manifest.json',{'schema':'pool_copy0_slots_repair_freeze_v3','files':{str(p.relative_to(ROOT)):sha(p) for p in files},'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'changes':changes,'plans':plans,'launch_candidate_sha256':sha(cp),'report_sha256':sha(rp),'manifest_sha256':sha(DEST/'manifest.json')},indent=2))

if __name__=='__main__':main()
