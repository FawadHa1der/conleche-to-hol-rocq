"""Bind only the resolver to the observed retry peer schema and direct maps."""
import ast,hashlib
from pathlib import Path
O=Path(__file__).parent.resolve();raw=(O/'build.draft03.py').read_bytes();assert hashlib.sha256(raw).hexdigest()=='f8d1dbbc4c65b3833eb0bbd203f33b3e5427733c5d127ea752fb4658b8d20ab2'
s=raw.decode()
def replace(a,b):
 global s
 assert s.count(a)==1,a;s=s.replace(a,b)
needle=" need(root['issuer']=='root'and root['independent_source_review']==peer_ref and root['source']==report['pending_control_parameters']['descriptors']['source'],'actual capture root/peer/source join')"
prefix=" need(root['schema']=='persistent_string_promotion_boundary_preparation_root_source_review_v10'and peer['schema']=='promotion_v13_actual_retry_capture_packet_independent_source_review_v1','exact current root/peer review schemas')\n need(peer['source_generation']==FIXED['generation']and peer['source']==report['pending_control_parameters']['descriptors']['source']and peer['command_template']==report['pending_control_parameters']['descriptors']['command_template'],'exact retry peer generation/source/command joins')\n"
replace(needle,prefix+needle)
replace("root['checked_files']==peer['proposed_runtime_checked_files']==report['runtime_checked_files']","root['checked_files']==peer['checked_files']==report['runtime_checked_files']")
replace("root['separate_required_runtime_data_inputs']==report['separate_required_runtime_data_inputs']","root['separate_required_runtime_data_inputs']==peer['separate_direct_authenticated_runtime_inputs']==report['separate_required_runtime_data_inputs']")
ast.parse(s)
with(O/'build.draft04.py').open('xb')as f:f.write(s.encode())
print({'sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode())})
