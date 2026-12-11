"""Root clearance of advisory width source; no payload/stat main is called."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-advisory-identity-width-source-v1';checked={}
SOURCE='87223ef03f0d5df5d85451586e2d919cd89ef433c52e8761aa1de0be97983758'
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()and p.is_file()
 b=p.read_bytes();assert len(b)<=32*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(read(p,h))
assert sys.flags.isolated and sys.dont_write_bytecode and len(sys.argv)==3
peer_path=Path(sys.argv[1]);peer_sha=sys.argv[2];peer=doc(peer_path,peer_sha)
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
assert peer['checked_files'][str(A/'observe.py')]==SOURCE
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(A/'manifest.json','d8c9a8913aa76aed62a2cbf476b986ead50707d0a19c24bd9f6e8c26fa6d00fe')
freeze=doc(A/'freeze.json','103101c6d34f72d6879d03427f927a6f75c25bdc6eb384119aa26a9b6f147738')
assert len(manifest['files'])==19
for p,h in manifest['files'].items():read(p,h)
source=read(A/'observe.py',SOURCE).decode();tree=ast.parse(source)
defs={n.name:ast.get_source_segment(source,n)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
for name in ('selected_paths','collect_widths','serializer_lengths_from_widths','modeled_identity','encoded_size'):
 for n in ast.walk(ast.parse(defs[name])):
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('open','read_bytes','read_text','read','stat','lstat')
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in ('open','source_read')
assert defs['collect_widths'].count('lstat(p)')==2
assert 'paths,parents=selected_paths(pins,sizes)'in defs['collect_widths']
assert "current.st_nlink==1"in defs['collect_widths']and "current.st_size==sizes[p]"in defs['collect_widths']
assert "'complete_identity_values_or_paths_duplicated':False"in defs['collect_widths']
assert "'boundary_final_U_K_R_growth_counted':False"in defs['serializer_lengths_from_widths']
assert 'No modeled rows emitted.'in defs['serializer_lengths_from_widths']
assert "physical_identity_or_current_absence_accepted':False"in source
assert "OUTPUT.mkdir(exist_ok=False)"in defs['main']and "path.open('xb')"in defs['write_new']
assert "'66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1'"in source
assert "leaf_count']==root['input_count']==15714"in defs['main']
assert "physical_bytes_stat_only']==root['physical_bytes_stat_only']==1879111469"in defs['main']
read(Path(__file__))
record={'schema':'promotion_v13_advisory_identity_width_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'observe.py'),'sha256':SOURCE},'source_author':'/root/phase_admission','independent_source_review':{'path':str(peer_path),'sha256':peer_sha},'selected_leaf_and_unique_ancestor_lstat_only':True,'fixed_metadata_bootstrap_reads_separate':True,'compact_decimal_widths_and_encoding_lengths_only':True,'modeled_capture_rows_never_written':True,'observed_widths_are_not_future_identity_acceptance':True,'actual_main_executed_by_this_review':False,'actual_payload_contents_read_by_this_review':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-advisory-identity-width-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
