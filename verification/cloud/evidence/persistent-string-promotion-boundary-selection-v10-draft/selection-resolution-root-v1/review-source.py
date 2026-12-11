"""Root clearance of bounded declaration/stat driver; does not execute the driver."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=C/'evidence/persistent-string-promotion-boundary-selection-v10-draft'
A=D/'selection-resolution-source-v1';checked={}
SOURCE='f6db91a2185e5458c7fb137eea9742e3fe833ca7e3727512899aa82e89d08e04'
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
assert peer['checked_files'][str(A/'resolve.draft03.py')]==SOURCE
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(A/'manifest-v3.json','54de733fd107843ff12435329ea78f436889eeb5fd787ce180071c53f7396a23')
freeze=doc(A/'freeze-v3.json','a8a56e3b34a13cc3e8bcae63afdf2b6589e8111b7a9f93013b9103e72f855f68')
assert len(manifest['files'])==54
for p,h in manifest['files'].items():read(p,h)
source=read(A/'resolve.draft03.py',SOURCE).decode();old=read(A/'resolve.draft02.py','473950cada9ab0b21a1c3892c6be402180a7a84294b5f823aa03c7d2367466ce').decode()
before="'sorted_first_pass_chunks_plus_join_raw_peak_bytes':peak,"
after="'sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes':peak,'raw_upper_envelope_scope':'Exact arithmetic from advisory sorted leaf sizes for retained prefix plus simultaneous chunks and joined leaf. It is an upper envelope, not an observed allocation or RSS peak; join may alias a single chunk, and Python object overhead is excluded.',"
assert old.count(before)==1 and old.replace(before,after)==source
tree=ast.parse(source);defs={n.name:ast.get_source_segment(source,n)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
for forbidden in ('read_bytes','read_text','open(','create_owner','make_provider','materialize','prepare('):assert forbidden not in defs['census']
assert "path.lstat()"in defs['census']and "'exact_selected_payload_hashes_verified':False"in defs['census']
assert "namespace['derive_declared_selection'](config_from_bytes,supplied)"in defs['resolve']
assert "out.mkdir(mode=0o755)"in defs['main']and "observed=census(pins,config['limits'])"in defs['main']
assert "os.O_EXCL"in defs['write_new']and "os.O_NOFOLLOW"in defs['write_new']
assert "set(contract)==ROLE_FIELDS"in defs['validate_role']
assert "parents(path)"in defs['output_path']and "output does not overlap selected leaves"in defs['output_path']
assert "metadata_directory_snapshots_are_not_a_race_free_identity_protocol"in source
read(Path(__file__))
record={'schema':'promotion_v13_selection_resolution_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'source_author':'/root/selection_resolution','checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'resolve.draft03.py'),'sha256':SOURCE},'independent_source_review':{'path':str(peer_path),'sha256':peer_sha},'selected_planner_sha256':'ec1c0319b1aae65a35e3ceec885f41b9029b7db0fe7a5ef22247b96f13afc917','source_metadata_hashing_and_advisory_payload_lstat_only':True,'no_driver_side_initial_map_additions':True,'configuration_and_output_provenance_do_not_select_themselves':True,'upper_envelope_is_not_measured_allocation_or_RSS':True,'driver_main_executed_by_this_review':False,'concrete_selection_derived_by_this_review':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-selection-resolution-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
