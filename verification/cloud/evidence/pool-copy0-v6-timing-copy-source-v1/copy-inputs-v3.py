#!/usr/bin/env python3
"""Copy-only diagnostic preparation. Never starts a compiler or proof job."""
import hashlib,json,math,os,re,stat,sys
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E=C/'evidence'
BUILD=Path('/workspace/.proof-native/linux-persistent-string-promotion-v6')
DEST=Path('/workspace/.proof-native/pool-copy0-v6-timing-diagnostic-v1')
ARCHIVE_DIR=E/'persistent-string-promotion-failure-v6'
TARGET='AguaLArenaPoolCopy0'
POOL_SHA='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
PLAN={'path':str(C/'persistent-string-promotion-linux-dependencies-v6.json'),'sha256':'6af111ba39961a98a347bcfaa86c7795d48ab4f3cbacdf95f9dd3e2e73d1b1f9'}
PROPOSAL={'path':str(E/'pool-copy0-v6-timing-diagnostic-source-v1/proposal.json'),'sha256':'1191f27466947debd1578708c52cb552b17d1f63ce867440b617acaa26ae29ff'}
EXPECTED={
 'root_preservation_disposition':C/'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json',
 'independent_preservation_review':C/'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json',
 'root_actual_review':C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json',
 'archive_manifest':ARCHIVE_DIR/'archive-manifest.json',
 'inventory_before':ARCHIVE_DIR/'inventory-before.json',
 'inventory_after':ARCHIVE_DIR/'inventory-after.json'}
FIELDS=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
OMIT=[TARGET+'.vo',TARGET+'.vos',TARGET+'.vok',TARGET+'.glob','.'+TARGET+'.aux']
CHECKED={}
FAILED_COLLECTION={'path':str(E/'persistent-string-promotion-gate-materialization-root-launch-v6/guard-tool-terminal-collection.json'),'sha256':'e4be7f068e6f13bebb742edfb900c18d36864eeca0fbd31e780c1d93cde9c3ab'}
def need(value,message):
    if not value:raise ValueError(message)
def sha(data):return hashlib.sha256(data).hexdigest()
def identity(s):return {k:getattr(s,'st_'+k) for k in FIELDS}
def digest(value):return type(value) is str and re.fullmatch('[0-9a-f]{64}',value) is not None
def descriptor(value):
    need(type(value) is dict and set(value)=={'path','sha256'} and type(value['path']) is str and digest(value['sha256']),'concrete exact descriptor')
    return value

def canonical(path):
    need(path.is_absolute() and '..' not in path.parts,'absolute lexical path')
    for parent in reversed(path.parents):
        st=parent.lstat();need(stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode) and parent.resolve(strict=True)==parent,'real canonical parent')
    need(path.resolve(strict=True)==path,'canonical path')
def stable_read(path,expected_sha,expected_size=None,max_bytes=16*1024*1024):
    canonical(path);before=path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=max_bytes,'bounded single-link regular file')
    if expected_size is not None:need(before.st_size==expected_size,'accepted byte size')
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC)
    with os.fdopen(fd,'rb') as stream:
        need(identity(os.fstat(stream.fileno()))==identity(before),'opened identity')
        data=stream.read(max_bytes+1)
        need(len(data)<=max_bytes and identity(os.fstat(stream.fileno()))==identity(before),'bounded stable read')
    need(identity(path.lstat())==identity(before) and sha(data)==expected_sha,'stable matching digest')
    return data

def strict_json(raw):
    def pairs(items):
        answer={}
        for key,value in items:
            need(key not in answer,'duplicate JSON key');answer[key]=value
        return answer
    def constant(value):raise ValueError('nonfinite JSON constant '+value)
    def finite_float(value):
        answer=float(value);need(math.isfinite(answer),'nonfinite JSON number');return answer
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=constant,parse_float=finite_float)

def doc(ref):
    descriptor(ref);p=Path(ref['path']);need(p.is_relative_to(C) and p.suffix=='.json','bounded repository metadata only')
    raw=stable_read(p,ref['sha256']);CHECKED[str(p)]=ref['sha256'];return strict_json(raw)

def no_overrides(env):
    blocked={'PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES'}
    for key,value in env.items():need(not value or not(key in blocked or key.startswith(('LD_','DYLD_'))),'active ambient override '+key)

def dependency_names(plan):
    need(plan['module_count']==694 and len(plan['modules'])==694,'fixed694 module plan')
    modules=plan['modules'];order=plan['order']
    need(len(order)==694 and len(set(order))==694 and set(order)==set(modules),'complete unique dependency order')
    need(modules[TARGET]['sha256']==POOL_SHA,'unchanged canonical Pool source')
    found=set();active=set()
    def visit(name):
        need(type(name) is str and re.fullmatch('[A-Za-z][A-Za-z0-9_]*',name) is not None and name in modules,'local module name')
        need(name not in active,'acyclic dependency graph')
        if name in found:return
        active.add(name)
        for child in modules[name]['imports']:visit(child)
        active.remove(name);found.add(name)
    for name in modules[TARGET]['imports']:visit(name)
    need(TARGET not in found and len(found)==586,'exact586 transitive objects')
    return [name+'.vo' for name in order if name in found]

def validate_chain(parameters,records):
    need(type(parameters) is dict and set(parameters)=={'schema',*EXPECTED,'execution_authorization','proof_acceptance','full_port_complete'},'exact parameter keys')
    need(parameters['schema']=='pool_copy0_v6_timing_copy_parameters_v1','parameter schema')
    for key in ('execution_authorization','proof_acceptance','full_port_complete'):need(parameters[key] is False,'no compiler/proof authority in copy parameters')
    for key,path in EXPECTED.items():need(descriptor(parameters[key])['path']==str(path),'fixed accepted metadata path '+key)
    final=records['root_preservation_disposition'];peer=records['independent_preservation_review'];root=records['root_actual_review'];manifest=records['archive_manifest']
    need(set(final)==set('failed_collection failed_session full_port_complete independent_review issuer originals_unchanged preserved_by_sessions proof_acceptance recorded_utc schema usable_as_origin whole_generation_manifest whole_generation_preserved'.split()),'exact13 final disposition fields')
    need(final['schema']=='persistent_string_promotion_later_failure_preservation_v7' and final['issuer']=='root','final root preservation issuer')
    need(final['failed_collection']==FAILED_COLLECTION,'exact70628 failed collection')
    need(final['failed_session']==70628 and final['independent_review']==parameters['independent_preservation_review'] and final['whole_generation_manifest']==parameters['archive_manifest'],'final root exact failed session and preservation links')
    need(type(final['preserved_by_sessions']) is list and len(final['preserved_by_sessions'])==1 and type(final['preserved_by_sessions'][0]) is int and final['preserved_by_sessions'][0]>0,'concrete archive session')
    need(set(peer)==set('blocking_findings checked_files failed_collection full_port_complete originals_unchanged preservation_collections proof_acceptance recorded_utc reviewer schema usable_as_origin whole_generation_manifest whole_generation_preserved'.split()),'exact13 peer review fields')
    need(peer['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and peer['blocking_findings']==[],'independent actual review passed')
    for key in ('root_actual_review','archive_manifest','inventory_before','inventory_after'):
        need(peer['checked_files'].get(parameters[key]['path'])==parameters[key]['sha256'],'peer authenticates supplied '+key)
    need(type(peer['preservation_collections']) is list and len(peer['preservation_collections'])==1,'single actual preservation collection')
    preserved_collection=descriptor(peer['preservation_collections'][0])
    need(preserved_collection['path']==str(E/'persistent-string-promotion-generation6-preservation-actual-v1/tool-terminal-collection.json'),'exactG6 preservation collection path')
    need(root['checked_files'].get(preserved_collection['path'])==preserved_collection['sha256'] and root['full_actual_dispatch_start_all_polls_terminal_verified'] is True,'root authenticates complete peer preservation terminal')
    need(peer['whole_generation_manifest']==parameters['archive_manifest'] and peer['failed_collection']==final['failed_collection'],'peer archive/failed collection agreement')
    need(root['schema']=='promotion_generation6_preservation_root_actual_review_v1' and root['issuer']=='root','root actual schema')
    need(type(root['actual_terminal_exit_code']) is int and root['actual_terminal_exit_code']==0 and type(root['actual_tool_session']) is int and root['actual_tool_session']>0 and root['actual_tool_session']==final['preserved_by_sessions'][0],'root actual successful preservation session')
    need(root['whole_failed_generation_preserved'] is True and root['originals_unchanged_during_preservation'] is True and root['archive_digest_rechecked'] is True,'root preservation readback accepted')
    need(root['archive_manifest_sha256']==parameters['archive_manifest']['sha256'] and root['archive']==manifest['archive'],'root actual exact manifest/archive binding')
    need(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v6' and manifest['outer_session']==70628 and manifest['outer_exit_code']==1,'exact failed generation archive')
    need(manifest['source_before_sha256']==POOL_SHA and manifest['originals_unchanged'] is True and manifest['whole_generation_preserved'] is True,'archive unchanged generation and source')
    need(manifest['single_gzip_envelope_crc_size_eof_checked'] is True and type(manifest['tar_end_zero_padding_bytes']) is int and manifest['tar_end_zero_padding_bytes']>=1024,'complete archive readback checks')
    need(manifest['archive']['path']==str(ARCHIVE_DIR/'whole-failed-generation.tar.gz') and digest(manifest['archive']['sha256']) and type(manifest['archive']['bytes']) is int and manifest['archive']['bytes']>0,'concrete archive descriptor')
    for record in (final,peer,manifest):
        need(record['whole_generation_preserved'] is True and record['originals_unchanged'] is True,'whole preservation accepted')
        for key in ('proof_acceptance','full_port_complete','usable_as_origin'):need(record[key] is False,'preservation grants no proof/origin credit')
    need(root['proof_acceptance'] is False and root['full_port_complete'] is False and root['failed_generation_usable_as_origin'] is False,'root actual grants no proof/origin credit')
    need(manifest['inventory_before_sha256']==parameters['inventory_before']['sha256'] and manifest['inventory_after_sha256']==parameters['inventory_after']['sha256'],'archive inventory digest bindings')
    need(records['inventory_before']==records['inventory_after'],'complete before/after inventories equal')
    return manifest,records['inventory_before']

def select_rows(inventory,names):
    need(len(names)==587 and len(set(names))==587 and names[0]==TARGET+'.v' and not set(names)&set(OMIT),'exact587 inputs, target outputs excluded')
    rows=[]
    for name in names:
        need(Path(name).name==name and '/' not in name,'single-component input')
        row=inventory['generation/'+name]
        need(all(type(row[k]) is int for k in FIELDS),'primitive inventory identity integers')
        need(row['path']==str(BUILD/name) and row['kind']=='file' and row['nlink']==1 and stat.S_ISREG(row['mode']) and digest(row['sha256']),'accepted regular inventory row')
        need(type(row['size']) is int and 0<=row['size']<=256*1024*1024,'bounded inventory size')
        rows.append(row)
    need(rows[0]['sha256']==POOL_SHA and sum(x['size'] for x in rows)<=2*1024**3,'unchanged source and finite copy bytes')
    return rows

def fsync_dir(path):
    fd=os.open(path,os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW|os.O_CLOEXEC)
    try:os.fsync(fd)
    finally:os.close(fd)

def copy_one(row,name):
    source=BUILD/name;target=DEST/name;canonical(source)
    before=source.lstat();need(identity(before)=={k:row[k] for k in FIELDS},'accepted original identity before copy')
    fd=os.open(source,os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC);h=hashlib.sha256();count=0
    with os.fdopen(fd,'rb') as inp:
        need(identity(os.fstat(inp.fileno()))==identity(before),'original opened identity')
        outfd=os.open(target,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_CLOEXEC,0o600)
        with os.fdopen(outfd,'wb') as out:
            while block:=inp.read(1024*1024):
                count+=len(block);need(count<=row['size'],'copy bounded by accepted size');out.write(block);h.update(block)
            out.flush();os.fsync(out.fileno())
        need(identity(os.fstat(inp.fileno()))==identity(before),'original stable through copy')
    need(identity(source.lstat())==identity(before) and count==row['size'] and h.hexdigest()==row['sha256'],'original identity/copy digest after copy')
    stable_read(target,row['sha256'],row['size'],256*1024*1024)
    return {'source':str(source),'destination':str(target),'sha256':row['sha256'],'bytes':row['size'],'source_inventory_identity':identity(before),'destination_identity':identity(target.lstat())}

def main():
    need(sys.flags.isolated and sys.flags.ignore_environment and sys.dont_write_bytecode and sys.flags.optimize==0,'isolated unoptimized -I -B invocation')
    no_overrides(os.environ);need(len(sys.argv)==3,'exact parameters path/hash arguments')
    parameter_ref={'path':sys.argv[1],'sha256':sys.argv[2]};parameters=doc(parameter_ref)
    # Reject unresolved descriptors before opening native payloads or creating a directory.
    for key in EXPECTED:descriptor(parameters[key])
    records={key:doc(parameters[key]) for key in EXPECTED};manifest,inventory=validate_chain(parameters,records)
    plan=doc(PLAN);proposal=doc(PROPOSAL);objects=dependency_names(plan)
    need(objects==proposal['future_copy_policy']['transitive_object_names'],'exact reviewed diagnostic dependency order')
    need(proposal['diagnostic_copy_cwd']==str(DEST) and proposal['future_copy_policy']['copy_manifest']==str(DEST/'diagnostic-input-manifest.json'),'exact reviewed diagnostic paths')
    names=[TARGET+'.v',*objects];rows=select_rows(inventory,names)
    canonical(DEST.parent);need(not DEST.exists() and not DEST.is_symlink(),'exclusive fresh destination')
    DEST.mkdir(exist_ok=False,mode=0o700);fsync_dir(DEST.parent)
    copied=[copy_one(row,name) for row,name in zip(rows,names,strict=True)]
    need(sorted(p.name for p in DEST.iterdir())==sorted(names),'only587 requested inputs copied')
    for row,item,name in zip(rows,copied,names,strict=True):
        need(identity((BUILD/name).lstat())==item['source_inventory_identity'],'original remains unchanged at final boundary')
        need(identity((DEST/name).lstat())==item['destination_identity'],'recorded destination identity before final read')
        stable_read(DEST/name,row['sha256'],row['size'],256*1024*1024)
        need(identity((DEST/name).lstat())==item['destination_identity'],'recorded destination identity after final read')
    need(all(not(DEST/name).exists() and not(DEST/name).is_symlink() for name in OMIT),'target outputs remain absent')
    report={'schema':'pool_copy0_v6_diagnostic_input_manifest_v1','parameters':parameter_ref,'accepted_preservation':{key:parameters[key] for key in EXPECTED},'archive':manifest['archive'],'archive_rehashed_or_decoded_by_copy_helper':False,'dependency_plan':PLAN,'reviewed_proposal':PROPOSAL,'source_generation':str(BUILD),'destination':str(DEST),'copied_files':copied,'copied_file_count':587,'copied_total_bytes':sum(x['bytes'] for x in copied),'input_sha256':{x['destination']:x['sha256'] for x in copied},'metadata_checked_files':CHECKED,'compiler_or_runner_executed':False,'kernel_audit_performed':False,'originals_modified':False,'diagnostic_only_no_acceptance':True,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
    out=DEST/'diagnostic-input-manifest.json';raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
    with out.open('xb') as stream:stream.write(raw);stream.flush();os.fsync(stream.fileno())
    fsync_dir(DEST);stable_read(out,sha(raw))
    print(json.dumps({'copy_manifest':{'path':str(out),'sha256':sha(raw)},'copied_file_count':587,'runner_input_count_including_manifest':588,'compiler_or_runner_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
