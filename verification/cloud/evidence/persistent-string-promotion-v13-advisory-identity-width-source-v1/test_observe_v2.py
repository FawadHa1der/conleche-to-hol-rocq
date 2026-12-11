"""Fictional lstat and serializer checks only; never calls production main."""
import copy,hashlib,importlib.util,json,stat,types
from pathlib import Path,PurePosixPath
D=Path(__file__).parent
spec=importlib.util.spec_from_file_location('_fictional_width_source',D/'observe.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
checks=[]
def need(v,label):
 assert v,label;checks.append(label)
def refusal(fn,label):
 try:fn()
 except(ValueError,KeyError,AttributeError):checks.append(label);return
 raise AssertionError('accepted '+label)
pins={'/fictional/z/nested':'a'*64,'/fictional/é\nquote"':'b'*64,'/fictional/a':'c'*64}
sizes={p:s for p,s in zip(pins,[0,1024,987654])}
paths,parents=m.selected_paths(pins,sizes)
snapshots={}
for i,p in enumerate(parents):
 snapshots[p]=types.SimpleNamespace(st_mode=stat.S_IFDIR|0o755,st_dev=12,st_ino=456+i,st_nlink=2+i)
for i,p in enumerate(paths):
 snapshots[p]=types.SimpleNamespace(st_mode=stat.S_IFREG|0o644,st_uid=1000+i,st_gid=123,st_dev=12,st_ino=123456+i,st_nlink=1,st_size=sizes[p],st_mtime_ns=-123456789-i,st_ctime_ns=1234567890123456789+i)
calls=[]
def fake_lstat(p):calls.append(p);return snapshots[p]
w=m.collect_widths(pins,sizes,fake_lstat)
need(calls==parents+paths,'exact sorted unique ancestor pass then sorted leaf pass')
need(len(calls)==len(set(calls))==len(paths)+len(parents),'exact finite stat callset, no duplicate or extra path')
need(w['payload_stat_calls']==len(calls),'reported stat count')
need(w['leaf_identity_decimal_widths']==[[len(str(getattr(snapshots[p],'st_'+k)))for k in m.LEAF_FIELDS]for p in paths],'all actual fictional leaf field widths exactly retained')
need(w['unique_ancestor_identity_decimal_widths']==[[len(str(getattr(snapshots[p],'st_'+k)))for k in m.PARENT_FIELDS]for p in parents],'all actual fictional ancestor field widths exactly retained')
need(w['sorted_leaf_paths_sha256']==hashlib.sha256(m.encode(paths)).hexdigest(),'leaf order bound to metadata')
need(w['sorted_unique_ancestor_paths_sha256']==hashlib.sha256(m.encode(parents)).hexdigest(),'ancestor order independently derived and bound')
need(all(w[k]is False for k in m.FALSE),'width output has no operational authority')
for value in (0,1,12,123456789,-1,-123456789,18446744073709551615):
 for field in m.LEAF_FIELDS:
  x=m.modeled_identity([len(str(value))],[field])[field]
  need(len(json.dumps(x))==len(json.dumps(value)),'encoded integer width preserved '+field+' '+str(value))
result=m.serializer_lengths_from_widths(pins,sizes,w)
need(result['physical_bytes_stat_only']==sum(sizes.values()),'physical sum is actual fictional sizes, not placeholders')
need(result['compact_pinmap_bytes']==len(m.encode(pins)),'exact compact declared map bytes')
need(result['five_capture_metadata_bytes_for_observed_widths']==result['compact_inventory_bytes']+2*result['each_compact_jsonl_bytes']+2*result['compact_pinmap_bytes'],'five distinct required capture metadata lengths')
need(all(result[k]is False for k in m.FALSE),'serializer output has no operational authority')
# Compare a valid minimum-width fixture against the independently reviewed pure serializer.
P=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-selection-phase-admission-source-v1/serializer-forecast-source-v1/serializer_lengths.py')
raw=P.read_bytes();need(hashlib.sha256(raw).hexdigest()=='04a91a9989338e9c23361f1fcd4aa5017f023fb6e385b14b7f91d84aeac5cbcc','exact reviewed serializer source')
ns={'__name__':'_fictional_prior_serializer'};exec(compile(raw,str(P),'exec',dont_inherit=True,optimize=0),ns)
minimum_snapshots={}
for p in parents:minimum_snapshots[p]=types.SimpleNamespace(st_mode=16384,st_dev=0,st_ino=0,st_nlink=1)
for p in paths:minimum_snapshots[p]=types.SimpleNamespace(st_mode=32768,st_uid=0,st_gid=0,st_dev=0,st_ino=0,st_nlink=1,st_size=sizes[p],st_mtime_ns=0,st_ctime_ns=0)
minimum_widths=m.collect_widths(pins,sizes,lambda p:minimum_snapshots[p])
actual_minimum=m.serializer_lengths_from_widths(pins,sizes,minimum_widths)
expected_minimum=ns['conditional_lengths'](pins,{p:{'declared_sha256':pins[p],'size':sizes[p]}for p in paths})['forecasts']['minimum_valid_field_width_with_advisory_sizes']
for key in ('compact_pinmap_bytes','compact_inventory_bytes','each_compact_jsonl_bytes'):need(actual_minimum[key]==expected_minimum[key],'independently reviewed minimum serializer agrees '+key)
need(actual_minimum['five_capture_metadata_bytes_for_observed_widths']==expected_minimum['inventory_two_journals_two_pinmaps_bytes'],'independent minimum five-file conservation')
need(actual_minimum['boundary_capture_shape_for_same_SC_paths_and_observed_widths']==expected_minimum['compact_boundary_capture_shape_for_same_path_set_bytes'],'independent minimum full nested boundary shape conservation')
#20-digit hypothetical sizes are rejected by the unchanged advisory physical cap.
wide_sizes={p:18446744073709551615 for p in paths}
wide=copy.deepcopy(w);wide['physical_bytes_stat_only']=sum(wide_sizes.values());wide['leaf_identity_decimal_widths']=[[20]*9 for p in paths];wide['unique_ancestor_identity_decimal_widths']=[[20]*4 for p in parents]
# The pure selected_paths precondition intentionally retains per-leaf caps, so the20-digit size fixture is rejected.
refusal(lambda:m.serializer_lengths_from_widths(pins,wide_sizes,wide),'oversized hypothetical size cannot cross advisory source physical cap')
for bad in ({'/relative':'a'*64},{'/a/../b':'a'*64},{'relative':'a'*64}):
 if '/relative'in bad:continue
 refusal(lambda b=bad:m.selected_paths(b,{p:1 for p in b}),'noncanonical fixture paths')
refusal(lambda:m.selected_paths({'/a':'bad'},{'/a':1}),'malformed digest declaration')
refusal(lambda:m.selected_paths({'/a':'a'*64},{'/a':True}),'boolean byte size')
refusal(lambda:m.selected_paths({'/a':'a'*64},{'/a':-1}),'negative byte size')
refusal(lambda:m.selected_paths({'/a':'a'*64},{'/a':m.MAX_LEAF+1}),'oversized leaf fixture')
refusal(lambda:m.selected_paths({'/a':'a'*64,'/a/b':'b'*64},{'/a':1,'/a/b':2}),'leaf/ancestor collision')
for kind,mutator in [
 ('symlink ancestor',lambda d:setattr(d[parents[0]],'st_mode',stat.S_IFLNK|0o777)),
 ('symlink leaf',lambda d:setattr(d[paths[0]],'st_mode',stat.S_IFLNK|0o777)),
 ('multiple links',lambda d:setattr(d[paths[0]],'st_nlink',2)),
 ('changed size',lambda d:setattr(d[paths[0]],'st_size',1)),
 ('nonprimitive stat',lambda d:setattr(d[paths[0]],'st_uid',True))]:
 altered=copy.deepcopy(snapshots);mutator(altered)
 refusal(lambda a=altered:m.collect_widths(pins,sizes,lambda p:a[p]),kind)
for kind,mutator in [
 ('missing width row',lambda d:d['leaf_identity_decimal_widths'].pop()),
 ('wrong path order hash',lambda d:d.update(sorted_leaf_paths_sha256='0'*64)),
 ('wrong parent order hash',lambda d:d.update(sorted_unique_ancestor_paths_sha256='0'*64)),
 ('wrong field order',lambda d:d['leaf_identity_fields'].reverse()),
 ('wrong byte census',lambda d:d.update(physical_bytes_stat_only=0)),
 ('boolean width',lambda d:d['leaf_identity_decimal_widths'][0].__setitem__(0,True)),
 ('zero width',lambda d:d['leaf_identity_decimal_widths'][0].__setitem__(0,0)),
 ('wrong actual size width',lambda d:d['leaf_identity_decimal_widths'][0].__setitem__(6,9))]:
 altered=copy.deepcopy(w);mutator(altered)
 refusal(lambda a=altered:m.serializer_lengths_from_widths(pins,sizes,a),kind)
# Verify no complete identity, positive capture row, declaration copy or input map is returned.
for record in (w,result):
 need(not(set(record)&{'identity','ancestors','first_reads','second_reads','leaf_identities','parent_identities','input_refs','inventory','rows'}),'no modeled positive capture rows or duplicate declarations emitted')
print(json.dumps({'fictional_source_checks':len(checks),'production_main_called':False,'payload_stat_called':False,'payload_contents_read':False,'full_port_complete':False},sort_keys=True))
with (D/'source-checks-v2.json').open('x')as f:json.dump({'checks':checks,'check_count':len(checks),'all_fixtures_fictional':True,'production_main_called':False,'payload_stat_called':False,'payload_contents_read':False,'proof_acceptance':False,'full_port_complete':False},f,indent=2,sort_keys=True);f.write('\n')
