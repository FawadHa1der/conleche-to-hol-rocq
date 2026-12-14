"""Add a successor independent test; retain all03 source/tests/results unchanged."""
from pathlib import Path
P=Path(__file__).parent
s=(P/'test03.py').read_text()
s=s.replace("SOURCE_NAME='build.draft03.py'","SOURCE_NAME='build.draft04.py'").replace("SOURCE_SHA='f8d1dbbc4c65b3833eb0bbd203f33b3e5427733c5d127ea752fb4658b8d20ab2'","SOURCE_SHA='cf9b46195fd699132167ab21993495e76c45e9a2b27d764c86ab991968a22fc6'")
a=s.index('old02=read(');b=s.index("n={'__name__'",a)
delta='''old03=read(P/'build.draft03.py','f8d1dbbc4c65b3833eb0bbd203f33b3e5427733c5d127ea752fb4658b8d20ab2')
expected=old03.decode()
anchor=" root=m.doc(root_ref);peer=m.doc(peer_ref)\\n"
extra=" need(root['schema']=='persistent_string_promotion_boundary_preparation_root_source_review_v10'and peer['schema']=='promotion_v13_actual_retry_capture_packet_independent_source_review_v1','exact current root/peer review schemas')\\n need(peer['source_generation']==FIXED['generation']and peer['source']==report['pending_control_parameters']['descriptors']['source']and peer['command_template']==report['pending_control_parameters']['descriptors']['command_template'],'exact retry peer generation/source/command joins')\\n"
assert expected.count(anchor)==1
expected=expected.replace(anchor,anchor+extra).replace("peer['proposed_runtime_checked_files']","peer['checked_files']").replace("root['separate_required_runtime_data_inputs']==report['separate_required_runtime_data_inputs']","root['separate_required_runtime_data_inputs']==peer['separate_direct_authenticated_runtime_inputs']==report['separate_required_runtime_data_inputs']")
check('04 exact explicit schema/maps/joins delta only',expected==raw.decode())
'''
s=s[:a]+delta+s[b:]
s=s.replace("peer={'source_review_passed':True,'blocking_findings':[],'proposed_runtime_checked_files':copy.deepcopy(report['runtime_checked_files']),**n['FALSE']}","peer={'schema':'promotion_v13_actual_retry_capture_packet_independent_source_review_v1','source_generation':copy.deepcopy(n['FIXED']['generation']),'source':copy.deepcopy(report['pending_control_parameters']['descriptors']['source']),'command_template':copy.deepcopy(report['pending_control_parameters']['descriptors']['command_template']),'source_review_passed':True,'blocking_findings':[],'checked_files':copy.deepcopy(report['runtime_checked_files']),'separate_direct_authenticated_runtime_inputs':copy.deepcopy(report['separate_required_runtime_data_inputs']),**n['FALSE']}")
s=s.replace("root={'issuer':'root'","root={'schema':'persistent_string_promotion_boundary_preparation_root_source_review_v10','issuer':'root'")
s=s.replace("('peer','proposed_runtime_checked_files')","('peer','checked_files')")
s=s.replace("'03 rejects conflicting separate-input peer '","'04 rejects conflicting separate-input peer '")
anchor="for key in params:\n"
extra='''for side in ['root','peer']:
 change=lambda d:d.update(schema='wrong_historical_schema')
 pp,m=fixture(root_change=change if side=='root'else None,peer_change=change if side=='peer'else None)
 refuse('exact current schema '+side,lambda pp=pp,m=m:n['resolve_review'](pp,m),'exact current root/peer review schemas')
for field in ['source_generation','source','command_template']:
 def change(d,field=field):d[field]['sha256']='0'*64
 pp,m=fixture(peer_change=change)
 refuse('peer exact metadata join '+field,lambda pp=pp,m=m:n['resolve_review'](pp,m),'exact retry peer generation/source/command joins')
pp,m=fixture(peer_change=lambda d:d.update(separate_direct_authenticated_runtime_inputs={}))
refuse('peer separate input map complete',lambda:n['resolve_review'](pp,m),'same separate binding/history direct inputs')
def mismatch(d):d['separate_direct_authenticated_runtime_inputs'][next(iter(d['separate_direct_authenticated_runtime_inputs']))]='0'*64
pp,m=fixture(peer_change=mismatch)
refuse('peer separate input map exact hashes',lambda:n['resolve_review'](pp,m),'same separate binding/history direct inputs')
def fallback(d):d['proposed_runtime_checked_files']=d.pop('checked_files')
pp,m=fixture(peer_change=fallback)
refuse('old proposed-runtime field alone has no fallback',lambda:n['resolve_review'](pp,m))
'''
assert s.count(anchor)==1;s=s.replace(anchor,extra+anchor)
s=s.replace("with(O/'review.json').open('xb')","with(O/'review-v2.json').open('xb')")
with(P/'test04.py').open('x')as f:f.write(s)
print('Created additive test04.py')
