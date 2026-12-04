"""Root terminal collection and retained archive/part authentication; no new archive."""
import datetime, hashlib, json, os, runpy, stat
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT=C/'evidence/native-conagua-failure-preservation-actual-launch-v4'
DEST=C/'evidence/native-conagua-default-failure-preservation-v4'
A=Path('/workspace/.proof-native/native-conagua-failure-preservation-jobs-v4/20261204T103234-3cf82e2ccab147f9bd26730423dc30dd')
checked={};identities={}
def require(x,m):
    if not x:raise RuntimeError(m)
def ident(s):return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_uid,s.st_gid,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def bind(p,want=None,cumulative=None):
    p=Path(p);require(p.resolve(strict=True)==p,'canonical file '+str(p));before=p.lstat();require(stat.S_ISREG(before.st_mode)and before.st_nlink==1,'regular singly linked file')
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW);h=hashlib.sha256();size=0
    with os.fdopen(fd,'rb')as f:
        require(ident(os.fstat(f.fileno()))==ident(before),'opened identity')
        while block:=f.read(1024**2):
            h.update(block);size+=len(block)
            if cumulative is not None:cumulative.update(block)
        require(ident(os.fstat(f.fileno()))==ident(before),'open identity after read')
    require(ident(p.lstat())==ident(before),'file changed');got=h.hexdigest();require(want is None or want==got,'hash '+str(p));checked[str(p)]=got;identities[str(p)]=ident(before);return size
def read(p,h=None):bind(p,h);return json.loads(Path(p).read_text())
def save(n,d):
    with (OUT/n).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
collection=read(OUT/'outer-session-collection.json');outcome=read(OUT/'outer-outcome.json');start=read(OUT/'launch-start.json')
require(collection['session_id']==12663 and collection['tool']=='write_stdin'and collection['tool_result']['exit_code']==0 and type(collection['tool_result']['exit_code'])is int,'exact collected terminal')
require(json.loads(collection['tool_result']['output'])==outcome and outcome['outer_exit_code']==0,'outcome linkage')
receipt=read(A/'receipt.json','2e43d8b0f8bdccfce21b309976608bbde0e53dee1d53d53edf9c37e76c3af38b')
require(receipt['status']=='command_passed_not_proof_accepted'and receipt['exit_code']==0 and receipt['failure']is None,'runner success')
candidate=read(C/'native-conagua-failure-preservation-launch-candidate-v4.json','231b9bab430dfca476dba6cd09b586c0928afbb821e56b2c85ba35e2e1672bb4')
require(receipt['command']==candidate['child_command_argv']and receipt['expected_outputs']==candidate['expected_outputs'],'exact reviewed command/outputs')
require(receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','runner')
for p,h in receipt['inputs'].items():bind(p,h)
for p,h in receipt['outputs'].items():bind(p,h)
require(set(x.name for x in A.iterdir())==set(receipt['evidence_files'])|{'receipt.json'},'complete raw attempt membership')
raw=OUT/'raw-archive-attempt';raw.mkdir()
for n,h in {**receipt['evidence_files'],'receipt.json':checked[str(A/'receipt.json')]}.items():
    bind(A/n,h)
    with (raw/n).open('xb')as f:f.write((A/n).read_bytes())
bind(outcome['outer_log'])
with (OUT/'outer-runner.log').open('xb')as f:f.write(Path(outcome['outer_log']).read_bytes())
runner_out=json.loads(Path(outcome['outer_log']).read_text());require(runner_out=={'attempt':str(A),'status':receipt['status'],'failure':None},'outer runner report')
manifest=read(DEST/'archive-manifest.json','7bedcf727fed3c5d2d5169b5a58edf3939fe6ca1a736fc0d72401bc75cb9df4e')
require(json.loads((A/'command.log').read_text())=={'path':str(DEST/'archive-manifest.json'),'sha256':checked[str(DEST/'archive-manifest.json')]},'child manifest report')
require(manifest['status']=='failed_attempt_preserved_raw_bytes_and_archive_integrity_verified'and manifest['original_runner_status']=='command_failed'and manifest['original_outer_exit_code']==1,'preservation disposition')
require(manifest['inventory_before']['sha256']==manifest['inventory_after']['sha256'],'unchanged original inventory')
for field in ('proof_acceptance','build_integrity_accepted','successful_native_audit_run','full_port_complete','originals_modified','byte_complete_Git_archive_claimed'):require(manifest[field]is False,'false preservation boundary')
for field in ('inventory_before','inventory_after','scope','request'):
    ref=manifest[field];bind(ref['path'],ref['sha256'])
archive=manifest['archive'];require(bind(archive['path'],archive['sha256'])==archive['bytes'],'archive size')
split=read(manifest['transport_parts']['path'],manifest['transport_parts']['sha256']);require(split['whole_archive']==archive,'split origin')
rows=split['parts_in_concatenation_order'];cumulative=hashlib.sha256();size=0;expected={'split-manifest.json'}
for i,row in enumerate(rows):
    p=Path(row['path']);require(p.parent==DEST/'archive-parts-v4'and p.name==f'part-{i:03}.bin'and row['index']==i and row['offset']==size,'exact ordered part')
    require(0<row['bytes']<=split['maximum_part_bytes']==67108864,'part bounds');require(bind(p,row['sha256'],cumulative)==row['bytes'],'part size');size+=row['bytes'];expected.add(p.name)
require(set(p.name for p in (DEST/'archive-parts-v4').iterdir())==expected,'exact part membership')
require(size==archive['bytes']==split['concatenation_bytes']and cumulative.hexdigest()==archive['sha256']==split['concatenation_sha256'],'complete concatenation')
require(set(p.name for p in DEST.iterdir())=={'whole-native-generation.tar.gz','inventory-before.json','inventory-after.json','preservation-scope.json','archive-manifest.json','archive-parts-v4','.gitignore'},'exact archive output membership')
bind(DEST/'.gitignore')
require((DEST/'.gitignore').read_bytes()==b'/whole-native-generation.tar.gz\n','whole archive retained with tracked transport parts')
for p,identity in identities.items():require(ident(Path(p).lstat())==identity,'retained terminal identity')
old=read(C/'evidence/failed-main-prefix1713-execute-actual-v2/post-terminal-group-absence.json','1306afcbb49c85f1bf3c1dc4507dfa3b2c7425a47e291fed08f3d7bf58af0928')
parser=C/'evidence/launch-hol-remaining100-actual-v5.py';bind(parser,'0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7');ns=runpy.run_path(str(parser),run_name='root_collection_only')
require(not any(old[k]for k in ('members','errors','disappeared')),'prior absence')
leaders=old['leaders']+[receipt['leader']]
try:scan=ns['scan_groups'](leaders)
except ns['GroupScanRefusal']as e:save('post-terminal-scan-refusal.json',e.report);raise
require(start['launcher_pid']not in [p['pid']for p in scan['observations']],'launcher absent')
scan.update(schema='native_conagua_failure_archive_terminal_absence_v4',leaders=leaders,leader=receipt['leader'],receipt={'path':str(A/'receipt.json'),'sha256':checked[str(A/'receipt.json')]},launcher_pid=start['launcher_pid'],launcher_pid_absent=True,proof_acceptance=False,full_port_complete=False)
save('post-terminal-group-absence.json',scan)
report={'schema':'native_conagua_failure_archive_root_terminal_observation_v4','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'session_id':12663,'outer_exit_code':0,'receipt':scan['receipt'],'checked_files':checked,'receipt_inputs_and_raw_outputs_authenticated':True,'archive':archive,'transport_parts':len(rows),'all_part_hashes_sizes_offsets_membership_and_concatenation_verified':True,'readback':manifest['readback'],'complete_tar_gzip_payload_metadata_validation_attributed_to_frozen_preserver_actual_run':True,'root_repeated_tar_decompression':False,'original_inventory_before_after_sha256':manifest['inventory_before']['sha256'],'original_native_failure_retained':True,'preservation_complete_with_recorded_scope':True,'scope':'Raw failed generation and selected controls,109Git metadata nodes hashed but not copied; no accepted native build or complete Git archive.','elapsed_seconds':receipt['elapsed_seconds'],'sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':receipt['minimum_headroom_bytes'],'proof_acceptance':False,'build_integrity_accepted':False,'successful_native_audit_run':False,'full_port_complete':False}
save('root-terminal-observation.json',report)
print(json.dumps({'root_record_sha256':hashlib.sha256((OUT/'root-terminal-observation.json').read_bytes()).hexdigest(),'groups':len(scan['groups']),'raw_rows':len(scan['observations']),'archive_bytes':archive['bytes'],'parts':len(rows)}))
