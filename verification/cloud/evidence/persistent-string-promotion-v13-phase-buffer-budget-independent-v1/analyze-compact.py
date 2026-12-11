"""Source/retained-metadata arithmetic only; no selected payload is accessed."""
import ast,datetime,hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';OWN=pathlib.Path(__file__).parent
H=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1';D=H.parent/'routes'
checked={}
def raw(p):
 p=pathlib.Path(p);assert p.is_relative_to(C)and p.suffix in('.py','.json','.md')and p.stat().st_size<=32*2**20
 b=p.read_bytes();checked[str(p)]=hashlib.sha256(b).hexdigest();return b
def doc(p):return json.loads(raw(p))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def size(v,pretty=True):
 encoder=json.JSONEncoder(sort_keys=True,indent=2 if pretty else None,separators=None if pretty else(',',':'),allow_nan=False)
 return sum(len(x.encode())for x in encoder.iterencode(v))+1
def save(n,v):
 with(OWN/n).open('x')as f:json.dump(v,f,sort_keys=True,indent=2);f.write('\n')
policy=doc(H/'fixed-policy.json');projection=doc(pathlib.Path(policy['physical_base_source']['path']));census=doc(pathlib.Path(projection['base_census']['path']))
assert checked[str(H/'fixed-policy.json')]==hashlib.sha256((H/'fixed-policy.json').read_bytes()).hexdigest()
pins=projection['physical_input_refs'];ids=census['lstat_identities'];sizes={p:ids[p]['size']for p in pins};P=sum(sizes.values());assert len(pins)==15311 and P==1857824235
sources=[H/'API.md',H/'DESIGN.md',H/'provider.draft01.py',H/'stream-verifier/stream_verifier.py',E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py',E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py',E/'persistent-string-promotion-final-boundary-review-source-v6/review.py',E/'persistent-string-promotion-final-boundary-review-source-v5/canonical_capture.py',E/'persistent-string-promotion-gate-materialization-source-v5/materialize.py',E/'persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py',E/'persistent-string-promotion-final-boundary-review-root-launch-v8/confirm-boundary.py',E/'persistent-string-promotion-recovery-gate-source-v12/recovery_operational_v12.py',E/'run-persistent-string-promotion-guard-v12.py',E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py']
segments={}
for p in sources:
 b=raw(p)
 if p.suffix=='.py':
  s=b.decode();segments[str(p)]={n.name:{'first_line':n.lineno,'last_line':n.end_lineno,'source_sha256':hashlib.sha256(ast.get_source_segment(s,n).encode()).hexdigest()}for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
save('source-segments-compact.json',segments)
provider_files=[H/'fixed-policy.json',H/'provider.draft01.py',H/'stream-verifier/stream_verifier.py']
provider_add={str(p):len(raw(p))for p in provider_files if str(p)not in pins}
packet_add={}
for p in sorted(H.rglob('*')):
 if p.is_file()and p.suffix in('.py','.json','.md')and str(p)not in pins:packet_add[str(p)]=len(raw(p))
prefix=0;join_peak=0;join_path=None
for p in sorted(pins):
 peak=prefix+2*sizes[p]
 if peak>join_peak:join_peak,join_path=peak,p
 prefix+=sizes[p]
assert prefix==P

# Exact existing encodings applied to known paths and conditional synthetic
# integer identities. These are lengths only, never new physical observations.
forecasts={}
for variant in('minimum_valid_width','historical_identity_proxy','uint64_width_envelope'):
 inventory={};reads={};canonical={};leafids={};parents={}
 for p,d in sorted(pins.items()):
  c=ids[p]
  if variant=='minimum_valid_width':i={'mode':32768,'uid':0,'gid':0,'dev':0,'ino':0,'nlink':1,'size':c['size'],'mtime_ns':0,'ctime_ns':0};a={'mode':16384,'dev':0,'ino':0,'nlink':1}
  elif variant=='historical_identity_proxy':i={'mode':33188,'uid':1000,'gid':1000,'dev':c['device'],'ino':c['inode'],'nlink':1,'size':c['size'],'mtime_ns':c['mtime_ns'],'ctime_ns':c['ctime_ns']};a={'mode':16877,'dev':27,'ino':9223372036854775807,'nlink':1000}
  else:i={k:18446744073709551615 for k in('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')};a={k:18446744073709551615 for k in('mode','dev','ino','nlink')}
  ancestors={str(a_path):dict(a)for a_path in reversed(pathlib.PurePosixPath(p).parents)};parents.update(ancestors);leafids[p]=i
  inventory[p]={'path':p,'expected_sha256':d,'identity':i,'ancestors':ancestors}
  reads[p]={'path':p,'expected_sha256':d,'bytes_observed':i['size'],'observed_sha256':d,'completed':True,'identity':i,'ancestors':ancestors,'error':None}
  canonical[p]={'path':p,'expected_sha256':d,'bytes_observed':i['size'],'observed_sha256':d,'before_identity':i,'opened_identity':i,'after_fd_identity':i,'after_identity':i,'parents_before':ancestors,'parents_after':ancestors,'completed':True,'error':None,'cleanup_error':None}
 closure={'schema':'persistent_string_promotion_boundary_canonical_identity_closure_v1','leaf_identities':leafids,'parent_identities':parents,'completed':True,'error':None,'leaf_count':len(pins),'parent_count':len(parents)}
 physical={'schema':'persistent_string_promotion_boundary_independent_canonical_capture_v1','file_count':len(pins),'total_bytes':P,'input_refs':pins,'leaf_identities':leafids,'parent_identities':parents,'first_reads':canonical,'second_reads':canonical,'final_identity_closure':closure,'two_complete_independently_opened_reads':True,'second_read_bytes_equal_retained_first_read':True,'physical_canonical_identity_observed':True,'archive_decoded':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 M=size(pins);I=size(inventory);J=sum(size(row,False)for row in reads.values());F=size(physical);Mc=size(pins,False);Ic=size(inventory,False);Fc=size(physical,False)
 forecasts[variant]={'assumed_known_leaf_count':len(pins),'input_refs_bytes':M,'inventory_bytes':I,'each_jsonl_bytes':J,'inventory_two_journals_two_pinmaps_bytes':I+2*J+2*M,'physical_capture_json_bytes':F,'within_existing_exact128MiB_confirmation_cap':F<=128*2**20,'is_actual_future_observation':False,'compact_pinmap_bytes':Mc,'compact_inventory_bytes':Ic,'compact_physical_capture_bytes':Fc,'compact_inventory_two_journals_two_pinmaps_bytes':Ic+2*J+2*Mc}
 del inventory,reads,canonical,leafids,parents,physical,closure


save("compact-forecast.json",{"schema":"promotion_v13_compact_metadata_conditional_size_forecast_v1","forecasts":forecasts,"checked_source_and_metadata":checked,"fresh_metadata_source_change_implemented":False,"physical_feasibility_accepted":False,"proof_acceptance":False,"full_port_complete":False})
print(json.dumps(forecasts,sort_keys=True))
