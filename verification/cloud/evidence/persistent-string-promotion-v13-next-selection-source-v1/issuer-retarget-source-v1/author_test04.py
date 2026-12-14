"""Adapt fixtures to the observed current peer schema; preserve old gap controls."""
import ast,hashlib
from pathlib import Path
O=Path(__file__).parent.resolve();s=(O/'test_build.py').read_text()
s=s.replace("source=O/'build.draft03.py'","source=O/'build.draft04.py'").replace('f8d1dbbc4c65b3833eb0bbd203f33b3e5427733c5d127ea752fb4658b8d20ab2','cf9b46195fd699132167ab21993495e76c45e9a2b27d764c86ab991968a22fc6').replace("O/'test-results.json'","O/'test04-results.json'").replace("'proposed_runtime_checked_files'","'checked_files'")
needle="peer={'source_review_passed':True,'blocking_findings':[],'checked_files':dict(runtime),**F}"
replacement="peer={'schema':'promotion_v13_actual_retry_capture_packet_independent_source_review_v1','source':source_ref,'command_template':pending['descriptors']['command_template'],'source_generation':n['FIXED']['generation'],'separate_direct_authenticated_runtime_inputs':dict(report['separate_required_runtime_data_inputs']),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(runtime),'proposed_runtime_checked_files':dict(runtime),**F}"
assert s.count(needle)==1;s=s.replace(needle,replacement)
needle="root={'issuer':'root','source_review_passed'";replacement="root={'schema':'persistent_string_promotion_boundary_preparation_root_source_review_v10','issuer':'root','source_review_passed'";assert s.count(needle)==1;s=s.replace(needle,replacement)
needle="result={'schema':'promotion_v13_retry_issuer_source_author_tests_v1'"
extra="""for field,value in [('schema','old-peer-schema'),('source_generation',{'path':n['FIXED']['generation']['path'],'sha256':'0'*64}),('source',{'path':source_ref['path'],'sha256':'0'*64}),('command_template',{'path':pending['descriptors']['command_template']['path'],'sha256':'0'*64}),('separate_direct_authenticated_runtime_inputs',{})]:
 p,mm=authority(peerchange={field:value});rejects('rehashed current peer contract '+field,lambda p=p,mm=mm:n['resolve_review'](p,mm))
p,mm=authority(rootchange={'schema':'old-root-schema'});rejects('current root schema required',lambda:n['resolve_review'](p,mm))
p,mm=authority(peerchange={'checked_files':{}});rejects('legacy proposed map cannot replace current checked map',lambda:n['resolve_review'](p,mm),'exact ten current capture source pins')
"""
assert s.count(needle)==1;s=s.replace(needle,extra+needle);ast.parse(s)
with(O/'test_build04.py').open('x')as f:f.write(s)
old=(O/'resolve_actual.py').read_text();new=old.replace("p=O/'build.draft03.py'","p=O/'build.draft04.py'").replace('f8d1dbbc4c65b3833eb0bbd203f33b3e5427733c5d127ea752fb4658b8d20ab2','cf9b46195fd699132167ab21993495e76c45e9a2b27d764c86ab991968a22fc6');ast.parse(new)
with(O/'resolve_actual04.py').open('x')as f:f.write(new)
print({'test_sha256':hashlib.sha256(s.encode()).hexdigest(),'actual_resolver_script_sha256':hashlib.sha256(new.encode()).hexdigest()})
