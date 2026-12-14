"""Create held source evidence only; no issuer import, target or authority record."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve();p=O/'build.draft02.py';raw=p.read_bytes();n={'__name__':'_pure_retry_issuer_source_builder'};exec(compile(raw,str(p),'exec'),n)
metadata={}
def read(ref):
 with Path(ref['path']).open('rb')as f:b=f.read(16*2**20+1)
 assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==ref['sha256'];metadata[ref['path']]=b;return b
def doc(ref):return n['strict'](read(ref))
for ref in n['FIXED'].values():read(ref)
gen=doc(n['FIXED']['generation']);root=doc(gen['root_source_clearance']);read(root['independent_source_review']);read(gen['source']);read(gen['parameters'])
for ref in gen['actual_placed_files'].values():read(ref)
for key in ('summary_source','summary_policy'):read(gen['conservation']['acceptance_conservation'][key])
req=n['strict'](metadata[n['CAPTURE']+'/root-request-template.json'])
for key in ('materializer','materializer_root_source_review'):read(req[key])
files,report=n['build_pending'](metadata)
def put(name,b):
 p=O/name
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
outputs={}
for name,b in [('adapter.proposal-v2.held.py',files['adapter_source']),('issue-request.pending.py',files['issuer_source']),('parameters.pending.json',n['encode'](report['pending_control_parameters'])),('pending-source-generation.json',n['encode'](report)),('pending-metadata.json',n['encode']({'input_refs':report['checked_source_metadata'],'metadata_count':len(metadata),'source_only':True,**n['FALSE']}))]:outputs[name]=put(name,b)
print(json.dumps({'source_sha256':hashlib.sha256(raw).hexdigest(),'outputs':outputs,'metadata_count':len(metadata),'root_review_hash_pending':True,'actual_target_writes':False},sort_keys=True))
