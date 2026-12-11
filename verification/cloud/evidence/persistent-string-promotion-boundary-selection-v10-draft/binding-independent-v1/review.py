"""Independent held binder02 review; positive proposed bytes stay in memory."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft'
A=D/'binding-source-v1';O=Path(__file__).parent;checked={};checks=[]
OLD='17851ed1537b321355c46613b0cebf4664dcb7792ed68116a4877cda695b060f'
NEW='0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58'
RECEIPT='/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json'
def need(v,label):
 assert v,label
 checks.append(label)
def read(p,h):
 p=Path(p);need(p.is_relative_to(C)or str(p)==RECEIPT,'explicit source/metadata path '+p.name)
 raw=p.read_bytes();need(len(raw)<=32*2**20,'bounded source/metadata '+p.name)
 need(hashlib.sha256(raw).hexdigest()==h,'exact source/metadata '+p.name)
 checked[str(p)]=h;return raw
def doc(p,h):return json.loads(read(p,h))
def no(call,label):
 try:call()
 except (ValueError,KeyError,TypeError):checks.append(label);return
 raise AssertionError('accepted '+label)
manifest=doc(A/'manifest-v2.json','3dda4918985ed03389a6d13c6787370293beaeb4621f7065b64e6733f8e1f45f')
freeze=doc(A/'freeze-v2.json','b6d238fd28e2aad5eef944b259e13b82a0b160b579aef00faae1e39664c1a4aa')
need(len(manifest['files'])==33 and freeze['manifest']['sha256']==checked[str(A/'manifest-v2.json')],'exact33-file author closure')
for p,h in manifest['files'].items():read(p,h)
oldraw=read(A/'build.py',OLD);raw=read(A/'build.draft02.py',NEW);text=raw.decode()
delta=" need(type(obs['blocking_findings'])is list and obs['blocking_findings']==[],'root source observation has no blocking findings')\n"
need(text.count(delta)==1,'one explicit empty-blocker precondition added')
reconstructed=text.replace(delta,'').replace("docs['driver_root_source_review'],obs):","docs['driver_root_source_review']):")
need(reconstructed.encode()==oldraw,'all remaining source bytes conserved after two exact preconditions')
ns={'__name__':'_independent_held_binder02'};exec(compile(raw,str(A/'build.draft02.py'),'exec'),ns)
oldns={'__name__':'_independent_held_binder01'};exec(compile(oldraw,str(A/'build.py'),'exec'),oldns)
tree=ast.parse(raw)
need(not any(isinstance(n,ast.If)for n in tree.body),'no operational module entrypoint')
for node in ast.walk(tree):
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Attribute):
  need(node.func.attr not in {'read_bytes','read_text','open','stat','lstat','now','utcnow','create_owner','make_provider','prepare','materialize','summary','accounting'},'no operational method '+node.func.attr)
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Name):
  need(node.func.id not in {'open','exec','eval','compile','input','print'},'no operational builtin '+node.func.id)
need(ns['MAX_METADATA_LEAF']==33554432 and ns['MAX_METADATA_TOTAL']==134217728,'unchanged32MiB/128MiB metadata caps')
fixture_raw=(O/'fictional_fixture.py').read_bytes();checked[str(O/'fictional_fixture.py')]=hashlib.sha256(fixture_raw).hexdigest()
fn={};exec(compile(fixture_raw,str(O/'fictional_fixture.py'),'exec'),fn);fixture=fn['fictional_fixture']
metadata={}
for ref in ns['FIXED'].values():metadata[ref['path']]=read(ref['path'],ref['sha256'])
known={}
for role,name,h in [
 ('combined_source_root','persistent-string-promotion-recovery-root-source-review-v13.json','19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c'),
 ('combined_source_peer','persistent-string-promotion-recovery-independent-source-review-v13.json','6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968'),
 ('materializer_root','persistent-string-promotion-boundary-builder-root-source-review-v8.json','aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'),
 ('materializer_peer','persistent-string-promotion-boundary-builder-independent-source-review-v8.json','675f88b5d2ac037796f7a66c71f60ed87938af566382ae47ef859f1f310686aa')]:
 p=C/name;metadata[str(p)]=read(p,h);known[role]={'path':str(p),'sha256':h}
f=fixture(ns,metadata,known);before=copy.deepcopy(f)
binding_raw,companion_raw,report=ns['build_records'](f['parameters'],f['metadata'])
need(f==before,'entire supplied fixture metadata/parameters remain unchanged')
binding=json.loads(binding_raw);companion=json.loads(companion_raw);base=f['fixed']['base']
expected_changes={'recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids','archive_representation'}
need(len(binding)==17 and set(binding)==set(base),'exact17 binding fields preserved')
changed={k for k in binding if type(binding[k])is not type(base[k])or binding[k]!=base[k]}
need(changed==expected_changes,'independent exactfive-field delta')
need(binding['input_refs']==f['pins']and len(binding['input_refs'])==8,'exact eight fictional leaves no insertion/pruning')
need(binding['post_disposition_jobs']==f['fixed']['prefix']['jobs']and binding['post_disposition_jobs'][:11]==base['post_disposition_jobs'],'all13 jobs exact and prior11 unchanged')
need([j['session_id']for j in binding['post_disposition_jobs']]==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576],'independent exactordered session vector/null')
need(companion['leaders']==f['fixed']['vectors']['leaders']and len(companion['leaders'])==704 and companion['leaders'][:585]==f['fixed']['old_history']['leaders'],'all704 leaders exact and prior585 unchanged')
need(binding['all_known_control_pids']==f['fixed']['vectors']['required_absent_pids']==companion['control_pids']and len(companion['control_pids'])==68,'exact68 recordedcontrols')
need(companion['post_disposition_sessions']==sorted(j['session_id']for j in binding['post_disposition_jobs']if j['session_id']is not None),'only genuine null omitted from positive-session vector')
expected_parts=[]
for index,item in enumerate(f['fixed']['parts']['parts']):
 expected_parts.append({'path':ns['FIXED']['parts']['path'].rsplit('/',1)[0]+'/'+item['name'],'sha256':item['sha256'],'bytes':item['bytes']})
need([p['bytes']for p in expected_parts]==[50331648,50331648,49558822],'independent48MiB split and exactpositive tail')
need(binding['archive_representation']=={'mode':'parts','whole':base['archive_representation']['whole'],'parts':expected_parts},'three normalized descriptors and unchanged whole descriptor')
need(sum(p['bytes']for p in expected_parts)==150222118 and all(set(p)=={'path','sha256','bytes'}for p in expected_parts),'MAT exact normalizedpart shape andtotal')
need(all(f['fixed']['decoder_receipt']['outputs'][p['path']]==p['sha256']==binding['input_refs'][p['path']]and f['rows'][p['path']]['size']==p['bytes']for p in expected_parts),'each normalizedpart joins fixedreceipt/selectedpin/advisorysize')
mat=read(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71').decode()
need("exact(part,'path sha256 bytes','ordered part descriptor')"in mat and "size==min(48*2**20,whole['bytes']-total)"in mat,'format matches unchanged MAT parts branch without invoking it')
need(companion['binding']=={'path':ns['D']+'/boundary-bindings.draft.json','sha256':hashlib.sha256(binding_raw).hexdigest()},'companion exact proposedbinding hash')
need(report['history_selection']['sha256']==hashlib.sha256(companion_raw).hexdigest(),'conservation exact proposedcompanion hash')
need(report['changed_binding_fields']==sorted(expected_changes)and report['unchanged_binding_fields']==sorted(set(base)-expected_changes),'conservation field lists exact')
for value,keys in [(binding,['proof_acceptance','full_port_complete']),(companion,['root_history_issued','complete_for_future_admission','future_prepared_history_same_hash_as_support_claimed','actual_prepare_executed','selected_payload_contents_read','current_process_absence_observed','execution_authorization','proof_acceptance','full_port_complete']),(report,['archive_bytes_read_or_decoded','physical_payload_hashes_reverified','root_history_issued','actual_binding_written','runtime_admission','execution_authorization','proof_acceptance','full_port_complete'])]:
 need(all(value[k]is False for k in keys),'output has only stated held authority')
need(ns['build_records'](f['parameters'],f['metadata'])==(binding_raw,companion_raw,report),'deterministic pure output')
need(oldns['build_records'](f['parameters'],f['metadata'])==(binding_raw,companion_raw,report),'both newpreconditions preserve all validfixture output bytes')
# Rehash every changed fictional rootobservation document and descriptor normally.
mutations=[
 ('observation',lambda d:d.update(blocking_findings=['FICTIONAL unresolved blocker']),'nonempty observation blockers'),
 ('observation',lambda d:d.update(blocking_findings=()),'blockers must primitive JSON list'),
 ('observation',lambda d:d.update(blocking_findings=False),'blockers cannot false sentinel'),
 ('observation',lambda d:d.update(recorded_utc='2031-01-01T03:00:00+00:00'),'binding before relied-on root observation'),
 ('observation',lambda d:d.update(recorded_utc='2031-01-01T01:00:00'),'observation UTC required'),
 ('observation',lambda d:d.update(source_observation_checked=1),'observation pass primitive true'),
 ('observation',lambda d:d['checked_files'].clear(),'root binds every checked descriptor'),
 ('observation',lambda d:d.update(payload_hashes_reverified=True),'no invented source-observation payload verification'),
 ('root',lambda d:d['independent_source_review'].update(sha256='0'*64),'exactroot/peerjoin'),
 ('root',lambda d:d.update(blocking_findings=['fiction']),'driverroot has no blockers'),
 ('peer',lambda d:d['checked_files'].update({ns['DRIVER']['path']:'0'*64}),'exactdriver hash inpeer'),
 ('provenance',lambda d:d['outputs']['declaration.json'].update(sha256='0'*64),'exactprovenance/outputjoin'),
 ('provenance',lambda d:d.update(source_and_config_provenance_do_not_select_themselves=False),'acyclic provenance required'),
 ('provenance',lambda d:d.update(concrete_runtime_binding_emitted=True),'provenance remains inert'),
 ('declaration',lambda d:d.update(file_count=True),'primitive source count'),
 ('declaration',lambda d:d.update(physical_bytes=0),'declaration has no physical observation'),
 ('declaration',lambda d:d['input_refs'].clear(),'complete nonempty selection'),
 ('census',lambda d:d.update(physical_bytes=d['physical_bytes']+1),'sourcecensus total recomputed'),
 ('census',lambda d:d.update(largest_leaf_bytes=d['largest_leaf_bytes']+1),'sourcecensus largest recomputed'),
 ('census',lambda d:d.update(sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes=d['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes']+1),'sourcecensus envelope recomputed'),
 ('census',lambda d:d.update(final_phase_budget_admitted=True),'sourcecensus remains advisory'),
 ('census',lambda d:next(iter(d['rows'].values())).update(size=True),'primitive advisorysize'),
 ('config',lambda d:d['known_source_anchors']['combined_source_root'].update(sha256='0'*64),'selected knownsource anchor relation'),
]
gap_labels={'nonempty observation blockers','binding before relied-on root observation'}
for target,edit,label in mutations:
 def change(name,value):
  if name==target:edit(value)
 bad=fixture(ns,metadata,known,change)
 if label in gap_labels:
  oldns['build_records'](bad['parameters'],bad['metadata']);checks.append('oldsource reproducedacceptance '+label)
 no(lambda bad=bad:ns['build_records'](bad['parameters'],bad['metadata']),'selected02 refuses '+label)
for key,value,label in [('root_confirms_complete_serial_history',False,'missingroot historyassertion'),('root_confirms_complete_serial_history',1,'primitive roottrue'),('recorded_utc','2000-01-01T00:00:00+00:00','prehistory timestamp'),('recorded_utc','2031-01-01T02:00:00+01:00','nonUTC proposedtime'),('execution_authorization',True,'execution authority'),('proof_acceptance',True,'proof authority')]:
 p=copy.deepcopy(f['parameters']);p[key]=value;no(lambda p=p:ns['build_records'](p,f['metadata']),label)
for key in ['source_observation','recorded_utc','prefix']:
 p=copy.deepcopy(f['parameters']);p.pop(key);no(lambda p=p:ns['build_records'](p,f['metadata']),'closedparameters require '+key)
for name in ['base','old_history','prefix','vectors','prefix_peer','parts','verification','preservation','decoder_receipt']:
 altered=dict(f['metadata']);altered[ns['FIXED'][name]['path']]+=b' '
 no(lambda altered=altered:ns['build_records'](f['parameters'],altered),'everyfixed metadata SHA required '+name)
# Independent direct semantic mutation challenges; real build additionally pins all these bytes.
for name,edit,label in [('prefix',lambda d:d['jobs'][3].update(session_id=0),'genuine null'),('base',lambda d:d['post_disposition_jobs'].reverse(),'old11 ordering'),('old_history',lambda d:d['leaders'].reverse(),'old585 leader prefix'),('vectors',lambda d:d['required_absent_pids'].append(599),'exec control exclusion'),('prefix_peer',lambda d:d.update(root_history_issued=True),'prefixcannot issuehistory')]:
 fixed=copy.deepcopy(f['fixed']);edit(fixed[name])
 no(lambda fixed=fixed:ns['derive_history'](fixed['base'],fixed['old_history'],fixed['prefix'],fixed['vectors'],fixed['prefix_peer']),'historymutation '+label)
for name,edit,label in [('parts',lambda d:d['parts'].reverse(),'part ordering'),('parts',lambda d:d['parts'][0].update(index=True),'primitivepart index'),('parts',lambda d:d['parts'][1].update(extra=1),'closedpart fields'),('parts',lambda d:d['parts'][2].update(bytes=0),'positiveexacttail'),('verification',lambda d:d.update(original_tool_terminal_collected=True),'lostterminal caveat'),('verification',lambda d:d.update(single_gzip_crc_size_eof_and_no_trailing_member=False),'priorindependent archive verification'),('decoder_receipt',lambda d:d['outputs'].clear(),'receiptpart output join')]:
 fixed=copy.deepcopy(f['fixed']);edit(fixed[name])
 no(lambda fixed=fixed:ns['parts_representation'](fixed['base'],fixed['parts'],fixed['verification'],fixed['preservation'],fixed['decoder_receipt'],f['pins'],f['rows']),'partmutation '+label)
whole=base['archive_representation']['whole'];dup={**f['pins'],whole['path']:whole['sha256']}
no(lambda:ns['parts_representation'](base,f['fixed']['parts'],f['fixed']['verification'],f['fixed']['preservation'],f['fixed']['decoder_receipt'],dup,f['rows']),'whole cannot remain selected beside parts')
for bad in [b'{"x":1,"x":2}',b'{"a":{"x":1,"x":2}}',b'1e999',b'-1e999',b'NaN',b'Infinity']:
 no(lambda bad=bad:ns['strict'](bad),'strict source JSON refuses '+bad.decode())
no(lambda:ns['AuthenticatedMetadata']({'/fiction':bytearray(b'x')}),'metadata buffers immutablebytes')
no(lambda:ns['AuthenticatedMetadata']({'/fiction':b'x'*(33554432+1)}),'sourceleaf32MiBplusone refuses')
block=b'x'*33554432
no(lambda:ns['AuthenticatedMetadata']({f'/fiction/{i}':block for i in range(5)}),'allprovided buffers bounded128MiB')
del block
fake={'/fiction/source':b'first'};reader=ns['AuthenticatedMetadata'](fake);reader.raw({'path':'/fiction/source','sha256':hashlib.sha256(b'first').hexdigest()});fake['/fiction/source']=b'second'
no(lambda:reader.raw({'path':'/fiction/source','sha256':hashlib.sha256(b'second').hexdigest()}),'one hash per authenticated metadata path evenafter mutation')
need(f['fixed']['prefix']['all_jobs_since_disposition_listed']is False and f['fixed']['prefix_peer']['complete_for_future_admission']is False,'historicalsupport never promoted')
report={'schema':'promotion_v13_binding_independent_source_review_v1','source_author':'/root/selection_resolution','reviewer':'/root/phase_admission/raw_lifetimes','source_review_passed':True,'blocking_findings':[],'source':{'path':str(A/'build.draft02.py'),'sha256':NEW},'author_manifest':{'path':str(A/'manifest-v2.json'),'sha256':checked[str(A/'manifest-v2.json')]},'author_freeze':{'path':str(A/'freeze-v2.json'),'sha256':checked[str(A/'freeze-v2.json')]},'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'independently_reproduced_and_closed_prior_gaps':['nonempty root-observation blocking findings','proposed timestamp before relied-on root observation'],'delta_from_prior_source':'Exactly two preconditions; all other source bytes identical, all three valid-fixture outputs identical.','fixture_scope':'Independently authored eight-leaf fictional root-observation metadata; actual pinned historical receipt/source metadata only. No actual root observation used for build_records. Proposed binding and companion bytes remain in memory and are not saved.','binding_conservation':'Exactfive changed fields out ofseventeen; all twelve others type-sensitively conserved. Eight fictional selected leaves copied exactly without additions/pruning.','history_conservation':'Exact13orderedjobs with originalnull; prior11job records and585leaders unchanged within704leaders/68controls. Current root completeness assertion required separately; source-prefix false flags untouched.','representation_conservation':'Exactlythree normalized path/sha256/bytes descriptors match frozen manifests, independent verification and historical decoder outputs, selected pins and advisory lengths. Whole descriptor remains unchanged and its physical path excluded; no archivebytes read or freshly verified.','root_observation_trust_boundary':'Caller selects exact root-reviewed source observation descriptor. Its source/metadata joins and recomputed advisory census are checked; the builder does not rerun the full planner or observe the current filesystem. Root actual issuance and runtime admission remain separate.','source_schema_and_timestamp_checks':'Selected02 requires empty primitive-list blockers and proposedUTC not before rootobservation, provenance, driverroot, preservedbinding/prefix/prefixpeer/currentcombined/MAT reviews. No peer timestamp is invented where the frozen peer lacks one.','actual_root_observation_used_for_binding':False,'candidate_binding_or_companion_bytes_saved':False,'actual_binding_or_history_issued':False,'actual_payload_or_archive_read_or_statted':False,'actual_provider_or_consumer_called':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'review.json').open('x')as out:json.dump(report,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({'checks':len(checks),'checked_files':len(checked),'review_sha256':hashlib.sha256((O/'review.json').read_bytes()).hexdigest(),'source_review_passed':True,'fictional_selection_count':8,'prior_gaps_reproduced_and_refused_by02':2,'candidate_bytes_saved':False,'full_port_complete':False},sort_keys=True))
