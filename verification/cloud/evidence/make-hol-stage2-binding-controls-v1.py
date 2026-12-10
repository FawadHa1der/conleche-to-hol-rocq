"""Additive source-only late-bound request digest controls; no execution."""
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
OLD=C/'evidence/hol-dynamic-stage2-linux-supervisor-source-v1/controls-v3'
DEST=C/'evidence/hol-dynamic-stage2-linux-binding-source-v1/controls-v4'
lineage=json.loads((OLD/'template-lineage-v1.json').read_bytes())
DEST.mkdir(parents=True)
insert=r'''
(* Read the post-compilation request digest; it cannot select a path or load.
   The host binds both this immutable file and the complete request bytes,
   and revalidates their exact relation before every ACK. *)
let request_digest =
  let path = file "request-digest.txt" in
  if Unix.realpath path <> path then failwith "STAGE2 noncanonical request digest path";
  let before = Unix.lstat path in
  if before.Unix.st_kind <> Unix.S_REG || before.Unix.st_nlink <> 1 ||
     before.Unix.st_perm land 0o222 <> 0
  then failwith "STAGE2 request digest file is not immutable regular input";
  let lines = read_regular "request-digest.txt" in
  let after = Unix.lstat path in
  if stable before <> stable after || before.Unix.st_perm <> after.Unix.st_perm
  then failwith "STAGE2 request digest identity changed";
  match lines with
  | [n;d] when n=nonce && String.length d=64 &&
      String.for_all (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) d -> d
  | _ -> failwith "STAGE2 bad nonce/digest input"
'''
rows=[]
for row in lineage['templates']:
    name=row['unit'].lower()+'.ml.in';before=(OLD/name).read_bytes()
    assert hashlib.sha256(before).hexdigest()==row['successor_template_sha256']
    text=before.decode();marker='let rec wait name expected ='
    assert text.count(marker)==1 and text.count('@@CONFIG@@')==1
    after=text.replace(marker,insert+'\n'+marker).encode()
    with (DEST/name).open('xb')as out:out.write(after)
    rows.append({'unit':row['unit'],'prior_template_sha256':row['successor_template_sha256'],
                 'successor_template_sha256':hashlib.sha256(after).hexdigest(),'source':str((DEST/name).relative_to(R))})
record={'schema':'hol_stage2_late_request_digest_controls_v1','templates':rows,
        'embedded_configuration_fields':['directory','nonce','object_paths'],
        'late_input':'request-digest.txt','late_input_fields':['nonce','canonical_exact_request_sha256'],
        'late_input_selects_paths_or_code':False,'new_compile_count':36,'dynamic_load_count':35,
        'original33_sources_changed':False,'actual_configurations':None,'execution_authorized':False,'full_port_complete':False}
with (DEST/'template-lineage-v1.json').open('x')as out:json.dump(record,out,indent=2,sort_keys=True);out.write('\n')
with (DEST/'v1-generation-cycle-witness.json').open('x')as out:
    json.dump({'schema':'hol_stage2_declared_generation_cycle_witness_v1',
               'edges':['embedded request digest -> compiled control bytes','compiled control bytes -> exact request object hashes','exact request bytes -> request digest'],
               'finding':'Cyclic and unconstructible in the declared sequential generation order; no claim that mathematical SHA256 fixed points are impossible.',
               'successor':'Embed nonce/runroot/fixedpaths; compile; bind complete exact request; publish immutable nonce+request-digest file; outer/root activation binds both hashes.',
               'exact_request_must_not_include_its_derived_digest_file_hash':True,
               'earlier_source_packets_unchanged':True,'actual_execution':False},out,indent=2,sort_keys=True);out.write('\n')
print('Three additive inert controls-v4 written; no static request digest embedded.')
