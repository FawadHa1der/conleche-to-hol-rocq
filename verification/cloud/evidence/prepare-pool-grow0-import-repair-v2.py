#!/usr/bin/env python3
"""Freeze only the missing Slots import repair and complete new pin maps."""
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
OLD_BUILD=Path('/workspace/.proof-native/linux-pool-copy0-facts-v1')
DEST=CLOUD/'evidence/pool-grow0-import-repair-v2'

def sha(path):
    with Path(path).open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()
def require(ok,message):
    if not ok:raise RuntimeError(message)
def read(path):return json.loads(Path(path).read_bytes())
def write(path,value):
    with Path(path).open('x') as stream:json.dump(value,stream,indent=2,sort_keys=True);stream.write('\n')

def main():
    preservation=CLOUD/'evidence/pool-copy0-facts-failure-v1/manifest.json'
    require(sha(preservation)=='eca3ea382606cd46c27449a2af8b63523a0be3dcd1831d78a29863d26908b873','failure preservation changed')
    saved=read(preservation)
    require(sha(ROOT/saved['archive'])==saved['archive_sha256'],'failure archive changed')
    old_path=OLD_BUILD/'AguaLArenaPoolGrow0.v';new_path=ROOT/'rocq/AguaLArenaPoolGrow0.v'
    require(sha(old_path)=='4706e72d9bb9fd86b31a976ba651d0a8a240b6167500c6c78cfb189fd8cd4919','old Grow0 changed')
    require(sha(new_path)=='5ba711544a5e4da5c59760870136e604326c7b51044e446c074d616b246aae75','new Grow0 changed')
    before=old_path.read_bytes();after=new_path.read_bytes()
    needle=b'X64Words AguaL AguaLArenaMemory AguaLArenaPool\n'
    require(before.count(needle)==2,'unexpected import locations')
    require(after==before.replace(needle,b'X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaPool\n'),'repair changes more than the two imports')
    deps_path=CLOUD/'rocq_dependencies.py'
    require(sha(deps_path)=='e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c','dependency parser changed')
    spec=importlib.util.spec_from_file_location('pinned_deps',deps_path);deps=importlib.util.module_from_spec(spec);spec.loader.exec_module(deps)
    require(sha(ROOT/'rocq/AguaLArenaPoolCopy0StringQuery.v')=='414969e1f3ad75be802fa4832d29cdc9c4ac481931479dc0e6a9e586688d4a99','query draft changed')
    definitions_before=before.split(b'Module AguaLArenaPoolGrow0.',1)[1]
    definitions_after=after.split(b'Module AguaLArenaPoolGrow0.',1)[1]
    require(definitions_before==definitions_after,'declarations/proofs changed')
    old_anchors={
      'pool-copy0-facts-linux-dependencies-v1.json':'4da4b33af509ff2837ee84db2be22ce08ea1b8c2886b88be35b8a838a7996906',
      'pool-copy0-string-query-linux-dependencies-v1.json':'72b4b1f71d5d0ab104478b2b70ae73905946055cc89cc515d01212a2b520359e',
      'pool-copy0-facts-root-launch-plan-v1.json':'290f4d18b0e4ad1a3baf63486c1e0bfb9f7ae8fc7375b531c8f2be1503bb8e09',
      'rocq_extend_partial_v3.py':'0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417',
      'rocq_extend.py':'d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    }
    for name,digest in old_anchors.items():require(sha(CLOUD/name)==digest,'frozen control changed: '+name)
    DEST.mkdir(exist_ok=False)
    for p,name in [(old_path,'AguaLArenaPoolGrow0.v1.v'),(new_path,'AguaLArenaPoolGrow0.v2.v'),(ROOT/'rocq/AguaLArenaPoolCopy0StringQuery.v','AguaLArenaPoolCopy0StringQuery.v')]:
        with (DEST/name).open('xb') as stream:stream.write(p.read_bytes())
    diff=''.join(difflib.unified_diff(before.decode().splitlines(True),after.decode().splitlines(True),fromfile='frozen-v1',tofile='candidate-v2'))
    with (DEST/'source.diff').open('x') as stream:stream.write(diff)
    plans={};files=[DEST/'source.diff',DEST/'AguaLArenaPoolGrow0.v1.v',DEST/'AguaLArenaPoolGrow0.v2.v',DEST/'AguaLArenaPoolCopy0StringQuery.v',Path(__file__)]
    for stem,target,count in [('pool-copy0-facts','AguaLArenaPoolCopy0Facts',589),('pool-copy0-string-query','AguaLArenaPoolCopy0StringQuery',623)]:
        old_plan=read(CLOUD/(stem+'-linux-dependencies-v1.json'))
        plan=deps.plan([target],extra_roots=[Path('/workspace/.proof-native/linux-generated')])
        require(plan['module_count']==len(plan['modules'])==len(plan['order'])==count,'closure size changed')
        require(set(plan['order'])==set(plan['modules'])==set(old_plan['modules']),'module set changed')
        seen=set()
        for name in plan['order']:
            row=plan['modules'][name];p=(ROOT/row['path']).resolve(strict=True)
            require(p.is_relative_to(ROOT) or p.is_relative_to(Path('/workspace/.proof-native/linux-generated')),'unpermitted source path')
            require(sha(p)==row['sha256'] and deps.imports(p)==row['imports'],'source/import mismatch')
            require(set(row['imports'])<=seen,'not topological');seen.add(name)
            if name!='AguaLArenaPoolGrow0':require(row==old_plan['modules'][name],'other source mapping changed: '+name)
            else:require(set(row['imports'])==set(old_plan['modules'][name]['imports'])|{'AguaLArenaSlots'},'unexpected import change')
        plan_path=CLOUD/(stem+'-linux-dependencies-v2.json');pins_path=CLOUD/(stem+'-linux-source-pins-v2.json')
        write(plan_path,plan);write(pins_path,{n:r['sha256'] for n,r in plan['modules'].items()})
        files.extend([plan_path,pins_path]);plans[stem]={'path':str(plan_path.relative_to(ROOT)),'sha256':sha(plan_path),'pins_path':str(pins_path.relative_to(ROOT)),'pins_sha256':sha(pins_path),'modules':count,'edges':sum(len(r['imports']) for r in plan['modules'].values()),'only_changed_module':'AguaLArenaPoolGrow0'}
    origin=Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
    require(sha(origin/'partial-result.json')=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3','partial certificate changed')
    require(sha(origin/'origin-info.json')=='cce66a5a521788fa0922ac36d5a3d876024989561187b724c34d35a212f2223e','partial info changed')
    info=read(origin/'origin-info.json');plan=read(ROOT/plans['pool-copy0-facts']['path'])
    selector=next(n for n in ast.parse((CLOUD/'rocq_extend.py').read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='select_reuse')
    ns={'validate_plan':lambda p:(p['order'],p['modules'],p['targets'])};exec(compile(ast.Module(body=[selector],type_ignores=[]),'<exact-pure-selector>','exec'),ns)
    reuse=ns['select_reuse'](info['modules'],plan);fresh=[n for n in plan['order'] if n not in reuse]
    require(len(reuse)==577 and len(fresh)==12,'reuse split changed')
    launch=read(CLOUD/'pool-copy0-facts-root-launch-plan-v1.json')
    argv=list(launch['command_argv'])
    for flag,value in [('--plan',str(ROOT/plans['pool-copy0-facts']['path'])),('--source-pins',str(ROOT/plans['pool-copy0-facts']['pins_path'])),('--build','/workspace/.proof-native/linux-pool-copy0-facts-v2')]:argv[argv.index(flag)+1]=value
    require(not Path(argv[argv.index('--build')+1]).exists(),'destination exists')
    candidate={k:launch[k] for k in ['driver_sha256','partial_certificate_sha256']}
    candidate.update({'schema':'pool_copy0_facts_import_repair_launch_candidate_v2','status':'prepared_for_root_review_not_execution','command_argv':argv,'plan_sha256':plans['pool-copy0-facts']['sha256'],'source_pins_sha256':plans['pool-copy0-facts']['pins_sha256'],'source_modules':589,'expected_reuse':577,'expected_compile':12,'fresh_compile_modules':fresh,'preserved_root_launch_sha256':old_anchors['pool-copy0-facts-root-launch-plan-v1.json'],'failure_preservation_sha256':sha(preservation),'launcher_environment':{'PYTHONDONTWRITEBYTECODE':'1'},'limits_unchanged':True,'actual_job_started':False,'proof_acceptance':False,'full_port_complete':False})
    launch_path=CLOUD/'pool-copy0-facts-launch-candidate-v2.json';write(launch_path,candidate);files.append(launch_path)
    report={'schema':'pool_grow0_import_repair_source_v2','status':'frozen_source_repair_pending_independent_diff_review_and_ordinary_elaboration','failure_preservation_sha256':sha(preservation),'archive_sha256':saved['archive_sha256'],'source_before_sha256':sha(old_path),'source_after_sha256':sha(new_path),'change':'Add AguaLArenaSlots to the Require Import and Import lists only. It declares zero_unsigned and one_unsigned used by existing unchanged proofs.','entire_module_declarations_and_proofs_unchanged':True,'module_body_sha256':hashlib.sha256(definitions_after).hexdigest(),'slots_source_sha256':sha(ROOT/'rocq/AguaLArenaSlots.v'),'old_controls_sha256':old_anchors,'plans':plans,'query_draft_unchanged_sha256':sha(ROOT/'rocq/AguaLArenaPoolCopy0StringQuery.v'),'launch_candidate_sha256':sha(launch_path),'compiler_executed':False,'kernel_executed':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False}
    report_path=CLOUD/'pool-grow0-import-repair-source-v2.json';write(report_path,report);files.append(report_path)
    manifest={'schema':'pool_grow0_import_repair_freeze_v2','files':{str(p.relative_to(ROOT)):sha(p) for p in files},'proof_acceptance':False,'full_port_complete':False}
    write(DEST/'manifest.json',manifest)
    print(json.dumps({'source_sha256':sha(new_path),'plans':plans,'launch_candidate_sha256':sha(launch_path),'report_sha256':sha(report_path),'manifest_sha256':sha(DEST/'manifest.json')},indent=2))

if __name__=='__main__':main()
