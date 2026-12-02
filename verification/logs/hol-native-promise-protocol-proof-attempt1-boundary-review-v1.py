"""Read-only exact failed promise request suffix and all13 native-parent boundary.
The prior61 manifest is historical;48 Linux identities are terminal by recorded exit.
No compiler, proof, FIFO read/write, signal, Docker or restoration action.
"""
# ORIGINAL_NATIVE_BODY_BEGIN
from pathlib import Path
import hashlib,json,subprocess,argparse,stat,datetime
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
P=L/'hol-native-fresh-table-inputs-retained-parent-identities-v1.json'
assert sha(P)=='7f2d6e7e3f51f3e4449dd831ec27effe46d2fde98e26285087b54a37e13747e4'
j=json.loads(P.read_text());I=R/j['linux_original_inventory'];assert sha(I)==j['linux_original_inventory_sha256']
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
native=[]
for e in j['native_parents']:
 d=e['identity'];pid=d['pid'];D=Path(e['session_directory'])
 group=[x for x in rows if x['pgid']==d['pgid']]
 assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
 assert not any(x['ppid']==pid for x in rows)
 actual=dict(pid=pid,pgid=d['pgid'],start_lstart=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip(),command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip())
 assert actual==d
 assert (D/'server.pid').read_text()==str(pid)+'\n' and not(D/'active.pid').exists()
 assert stat.S_ISFIFO((D/'queue').stat().st_mode)
 assert sha(D/'baseline-units.txt')==e['baseline_sha256'] and len((D/'baseline-units.txt').read_text().splitlines())==e['baseline_units']
 native.append(dict(identity=actual,baseline_units=e['baseline_units'],idle_group=True,no_children=True,no_active_file=True))
# ORIGINAL_NATIVE_BODY_END

# Original exact native13 identity/idle/baseline check above is preserved byte for byte.
assert len(native)==13
original=L/'hol-native-fresh-table-inputs-retained-parents-review-v1.py';assert sha(original)=='b86a7e99bfb4cc059838b0d641fba7ecee1a4da11894a737e9233e1a4443191b'
expected=original.read_text().split('# The stdin program below')[0];expected=expected[expected.index('from pathlib import Path'):]
assert Path(__file__).read_text().split('# ORIGINAL_NATIVE_BODY_BEGIN\n',1)[1].split('# ORIGINAL_NATIVE_BODY_END\n',1)[0]==expected
incident=L/'docker-proof-container-external-exit-20261202.json';assert sha(incident)=='015c4c833692257af4f67cc79da0b9dfa450e0875d6af2b5ff80bec04bb6ee48'
assert json.loads(incident.read_text())['state_before_restart']['ExitCode']==137
C=L/'hol-native-promise-protocol-proof-attempt1-checkpoint.json';assert sha(C)=='6351d23fda1f73b5b953e55fecba95e7b999752a0323fae36574a09927ba0bcc';c=json.loads(C.read_text())
P=L/'hol-native-promise-protocol-proof-proposal-v1.json';assert sha(P)==c['proposal_sha256']=='a62ba9eb7a411fc6b19a3d72b34bbf2ab3fd280cff741c25997d26ab6da261dc';p=json.loads(P.read_text())
for path,h in p['pinned_files'].items():assert sha(path)==h,('changed input',path)
assert c['status']=='native_promise_protocol_proof_failed_or_guarded' and c['guard_stop']is None and c['cleanup']==[] and c['discovery_errors']==[]
assert not c['new_parent_retained'] and c['remaining_authenticated_new_processes']==[] and not c['old_active_file_exists']
assert c['request_sent'] and c['child_acknowledged'] and c['child_identity']==c['acknowledged_identity']
assert c['request_write_state']['offset']==c['request_bytes']==668 and not c['request_write_state']['events']
pos=0
for call in c['request_write_state']['calls']:
 assert call['offset']==pos and 0<=call['count']<=call['requested']<=c['pipe_buf'];pos+=call['count']
assert pos==668 and c['pipe_buf']==512
Q=Path(p['request_directory']);OD=Path(p['old_session_directory']);ND=Path(p['new_session_directory'])
assert (Q/'request.txt').read_bytes()==('\t'.join(p['load_objects'])+'\n').encode()
assert sha(Q/'request.txt')==p['request_sha256']==c['request_sha256']
assert sha(c['target_log'])==c['target_log_sha256']=='22af1faa4c075ce497e1214bf2ba2bd499098649a8188e745066554332a060e4'
target=Path(c['target_log']).read_text();assert (OD/'session.log').read_bytes()[c['old_log_offset']:]==target.encode()
assert target.count('[NATIVE PROMISE PROTOCOL ADMITTED] 35793 '+p['nonce'])==1
assert target.count('[NATIVE STATIC FOURTH32 FAIL]')==target.count('[NATIVE STATIC FOURTH32 CHILD EXIT] 1')==target.count('[NATIVE STATIC FOURTH32 READY]')==1
assert target.index('[NATIVE PROMISE PROTOCOL ADMITTED]')<target.index('[NATIVE STATIC FOURTH32 FAIL]')<target.index('[NATIVE STATIC FOURTH32 CHILD EXIT] 1')<target.index('[NATIVE STATIC FOURTH32 READY]')
assert target.endswith('[NATIVE STATIC FOURTH32 READY]\n')
assert 'parse_inductive_type_specification: junk after def'in target and 'source_promise_state_INDUCT'in target
assert '[SOURCE ACTUAL PROMISE PROTOCOL VERIFIED]'not in target and '[NATIVE PROMISE PROTOCOL EXPORT]'not in target and '[NATIVE PROMISE PROTOCOL SERVER STARTED]'not in target
assert ND.is_dir()and not list(ND.iterdir())and not(OD/'active.pid').exists()
child=c['child_identity'];alive=[x for x in rows if x['pid']==child['pid']]
if alive:
 birth=subprocess.check_output(['/bin/ps','-p',str(child['pid']),'-o','lstart='],text=True,timeout=10).strip();assert birth!=child['start_lstart']
assert not [x for x in rows if x['pgid']==child['pgid']]
selected=next(x for x in native if x['identity']['pid']==3731);assert selected['identity']==c['old_parent_identity']==p['old_parent_identity']and selected['baseline_units']==429
idle=L/'hol-native-static-fourth32-idle-v1.py';assert sha(idle)=='002ab82d019c175c4b397883bee945464a02536d8d99e638f9b8a297bf955567'
r=subprocess.run([p['python'],str(idle),'--checkpoint',p['old_checkpoint'],'--checkpoint-sha256',p['old_checkpoint_sha256']],capture_output=True,text=True,check=True,timeout=30);oldidle=json.loads(r.stdout)
assert oldidle['new_parent']==p['old_parent_identity'] and oldidle['no_active_child']
result=dict(status='failed_promise_request_complete_child_reaped_native13_exact_idle',reviewer_sha256=sha(__file__),failed_checkpoint_sha256=sha(C),proposal_sha256=sha(P),native_parents=native,native_count=13,linux_terminal_count=48,
 child_actual_exit_code=1,child_reaped_by_retained_parent=True,authenticated_child_group_absent=True,old_parent_identity=p['old_parent_identity'],old_parent_idle_review=oldidle,
 complete_request_bytes=668,no_partial_queue_frame=True,exact_failed_suffix_sha256=sha(c['target_log']),old_parent_ready=True,new_parent_created=False,new_session_directory_empty=True,accepted_exports=0,
 original_proof_inputs_unchanged=True,guard_stop=False,initializer_failure='parse_inductive_type_specification: junk after def at source_promise_state',
 no_compiler_proof_fifo_signal_container_or_parent_action=True,next_request_requires_separate_review_and_grant=True)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);opts=ap.parse_args();out=Path(opts.output);assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],report=str(out),sha256=sha(out)),indent=2))
