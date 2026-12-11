"""Source-only core metadata consumer lifetime supplement."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OUT=E/'persistent-string-promotion-v13-selection-phase-admission-source-v1'
checked={};checks=[]
def read(p,h):
 p=Path(p);raw=p.read_bytes();assert p.is_relative_to(C)and len(raw)<=32*2**20
 actual=hashlib.sha256(raw).hexdigest();assert actual==h
 checked[str(p)]=h;return raw.decode()
def need(v,label):assert v,label;checks.append(label)
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
fragment=read(E/'persistent-string-promotion-v13-post-acceptance-source-v1/metadata_summary.py','784a426b80e929e9554fbf0cc4827f6732cc8326332ad5e47675132a45fa6b9d')
builder=read(E/'persistent-string-promotion-v13-post-acceptance-source-v1/build.py','2399b15ddcddd9afe74caa395455e385e4dab62f2d9d9b6612b39218eb86ebd1')
prep=read(E/'persistent-string-promotion-boundary-preparation-source-v8/acceptance/confirm-preparation.candidate.py','893755baaf13201d03f4cf7f902e4bb3447304683a4ebe7625507cd2ba08a494')
post=read(E/'persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py','33b6796d7771e5747cf3486bcc0d6de2deeac353d5d5525d1027e03c2b506cde')
f=defs(fragment);p=defs(prep);w=defs(post)
need("raw=read_raw(value)"in f['load_metadata_summary']and"retained[path]=raw"in f['load_metadata_summary'],'helper retains returned authenticated source/policy byte objects')
need("compile(retained[path]"in f['load_metadata_summary'],'helper creates another summary namespace')
need("history_raw" in f['validate_initial_preparation_summary']and"sizes[path]=len(history_raw)"in f['validate_initial_preparation_summary'],'initial metadata summary uses same raw generated history')
need("old_sizes=authenticated_inventory_sizes" in f['validate_writer_summary_metadata']and"all_sizes=authenticated_inventory_sizes"in f['validate_writer_summary_metadata'],'post holds original and complete inventory-derived size maps concurrently')
need(f['validate_writer_summary_metadata'].count("summary['validate_summary']")==2,'post validates original and expanded summary separately')
need("read.raw" in builder and"lambda value:read(pathlib.Path(value['path']),value['sha256'])"in builder,'distinct preparation read and writer cached Metadata.raw adapters')
need("raw=p.read_bytes()"in p['read']and"cache"not in p['read'],'baseline preparation confirmer read has no retained metadata cache')
need("MAX_META=64*2**20;MAX_META_TOTAL=256*2**20"in post,'writer metadata leaf/cache caps unchanged')
need("self.cache[key]=raw"in w['Metadata']and"return self.cache[key]"in w['Metadata'],'writer summary source/policy bytes alias existing or newly charged metadata cache entries')
need("self.total+=before[0]['size']"in w['Metadata'],'new source/policy cache entries charged before contents read')
need("rows=[json.loads(line)for line in read(A/journal).splitlines()]"in prep,'preparation confirmer retains parsed first rows during next journal RHS evaluation')
need("raw=read_raw(value)"in fragment and"len(raw)<=16*2**20"in fragment,'fragment16MiB validation occurs after caller read, not a new pre-read guard')
path=Path(__file__);checked[str(path)]=hashlib.sha256(path.read_bytes()).hexdigest()
record={'schema':'promotion_v13_core_metadata_phase_source_supplement_v1','reviewer':'/root/phase_admission','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,
 'preparation_confirmer_lifetimes':['Separate metadata process, no retained full SC payload map','prepared_raw and history_raw now remain named while parsed prepared/history objects and summary checks execute','Existing journal list comprehension can overlap prior parsed row list with new raw/split lines/parsed rows','Summary policy/source reader returns exact raw bytes; no cache is introduced by fragment; parsed policy and compiled namespace are separate heap','16MiB helper validation occurs after underlying read; do not mislabel it as pre-read limit'],
 'writer_post_lifetimes':['Metadata cache retains and charges new summary source/policy raw entries under unchanged64MiB leaf/256MiB total','Summary helper aliases those cache bytes; creates namespace, parsed policy and original+expanded size maps','Original and expanded validate_summary calls are sequential but namespace cycles and allocator effects have no explicit release guarantee','Journal line lists, parsed inventory/doc graphs and cached raw bytes must be assessed separately from provider P model'],
 'metadata_summary_operation_performed':False,'actual_acceptance_created':False,'all_current_metadata_bytes_counted':False,'whole_heap_or_rss_bound_proved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=OUT/'metadata-post-ledger.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'source_supplement':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks':len(checks),'full_port_complete':False},sort_keys=True))
