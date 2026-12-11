"""Pure fictional binding tests. No production observation or output is created."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;SOURCE=H/'build.draft02.py';raw=SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58'
ns={'__name__':'_fictional_binding_test','__file__':str(SOURCE)};exec(compile(raw,str(SOURCE),'exec'),ns)
checks=[]
def yes(value,label):
 assert value,label;checks.append(label)
def no(call,label):
 try:call()
 except (ValueError,KeyError,TypeError):checks.append(label)
 else:raise AssertionError('accepted '+label)
def ref(path,b):return {'path':str(path),'sha256':hashlib.sha256(b).hexdigest()}
metadata={}
for name,value in ns['FIXED'].items():
 b=Path(value['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==value['sha256'];metadata[value['path']]=b
fixed={k:json.loads(metadata[v['path']])for k,v in ns['FIXED'].items()}
jobs,leaders,controls=ns['derive_history'](fixed['base'],fixed['old_history'],fixed['prefix'],fixed['vectors'],fixed['prefix_peer'])
yes(len(jobs)==13 and len(leaders)==704 and len(controls)==68,'exact historical13/704/68metadata')
yes(jobs[:11]==fixed['base']['post_disposition_jobs'],'all eleven old jobs conserved')
yes(leaders[:585]==fixed['old_history']['leaders'],'all585old leaders conserved')
for which,edit,label in [
 ('prefix',lambda d:d['jobs'].reverse(),'reordered jobs'),
 ('prefix',lambda d:d['jobs'][3].update(session_id=0),'null session replaced'),
 ('vectors',lambda d:d['leaders'].pop(),'missing leader'),
 ('vectors',lambda d:d['required_absent_pids'].append(599),'exec service exclusion'),
 ('prefix_peer',lambda d:d.update(complete_for_future_admission=True),'historical peer promoted to admission')]:
 bad=copy.deepcopy(fixed);edit(bad[which])
 no(lambda bad=bad:ns['derive_history'](bad['base'],bad['old_history'],bad['prefix'],bad['vectors'],bad['prefix_peer']),label)

# Deliberately small fictional selection: only three successful parts plus four
# real current source-review JSONs. It is not the production planner declaration.
known={}
C=Path(ns['C'])
for name,file in [('combined_source_root','persistent-string-promotion-recovery-root-source-review-v13.json'),('combined_source_peer','persistent-string-promotion-recovery-independent-source-review-v13.json'),('materializer_root','persistent-string-promotion-boundary-builder-root-source-review-v8.json'),('materializer_peer','persistent-string-promotion-boundary-builder-independent-source-review-v8.json')]:
 p=C/file;b=p.read_bytes();r=ref(p,b);known[name]=r;metadata[str(p)]=b
pins={};rows={}
for part in fixed['parts']['parts']:
 p=str(Path(ns['FIXED']['parts']['path']).parent/part['name']);pins[p]=part['sha256'];rows[p]={'declared_sha256':part['sha256'],'size':part['bytes'],'lstat_snapshot':{'size':part['bytes']}}
for value in known.values():
 p,h=value['path'],value['sha256'];pins[p]=h;size=len(metadata[p]);rows[p]={'declared_sha256':h,'size':size,'lstat_snapshot':{'size':size}}
rep=ns['parts_representation'](fixed['base'],fixed['parts'],fixed['verification'],fixed['preservation'],fixed['decoder_receipt'],pins,rows)
yes(rep['mode']=='parts'and len(rep['parts'])==3,'three-part source selection')
yes(rep['whole']==fixed['base']['archive_representation']['whole'],'whole descriptor exact preservation')
yes(sum(p['bytes']for p in rep['parts'])==150222118,'exact normalized successful whole byte count')
yes(all(set(p)=={'path','sha256','bytes'}for p in rep['parts']),'MAT normalized part row shape')
for which,edit,label in [
 ('parts',lambda d:d['parts'].reverse(),'part reordering'),
 ('parts',lambda d:d['parts'][0].update(name='wrong.part-000'),'part name mutation'),
 ('parts',lambda d:d['parts'][1].update(bytes=1),'part size mutation'),
 ('parts',lambda d:d['parts'][0].update(sha256='0'*64),'part digest mutation'),
 ('parts',lambda d:d['concatenation'].update(materialized_combined_copy=True),'invented combined copy'),
 ('verification',lambda d:d.update(original_tool_terminal_collected=True),'lost historical terminal invented'),
 ('preservation',lambda d:d['archive'].update(sha256='0'*64),'whole archive identity mismatch'),
 ('decoder_receipt',lambda d:d['outputs'].clear(),'decoder output authority missing')]:
 bad=copy.deepcopy(fixed);edit(bad[which])
 no(lambda bad=bad:ns['parts_representation'](bad['base'],bad['parts'],bad['verification'],bad['preservation'],bad['decoder_receipt'],pins,rows),label)
whole=fixed['base']['archive_representation']['whole'];extra={**pins,whole['path']:whole['sha256']}
no(lambda:ns['parts_representation'](fixed['base'],fixed['parts'],fixed['verification'],fixed['preservation'],fixed['decoder_receipt'],extra,rows),'redundant physical whole')
badrows=copy.deepcopy(rows);badrows[rep['parts'][0]['path']]['size']+=1
no(lambda:ns['parts_representation'](fixed['base'],fixed['parts'],fixed['verification'],fixed['preservation'],fixed['decoder_receipt'],pins,badrows),'part stat size mismatch')

F=H/'FICTIONAL_METADATA_NOT_WRITTEN'
def retain(name,value):
 b=ns['encode'](value);r=ref(F/name,b);metadata[r['path']]=b;return r
false=ns['FALSE']
peer={'source_review_passed':True,'blocking_findings':[],'checked_files':{ns['DRIVER']['path']:ns['DRIVER']['sha256']},**false}
peer_ref=retain('driver-peer.json',peer)
root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':peer['checked_files'],'independent_source_review':peer_ref,'recorded_utc':'2030-01-01T00:00:00+00:00',**false}
root_ref=retain('driver-root.json',root)
config={'schema':'persistent_string_promotion_selection_v10_held_configuration_v1','known_source_anchors':known,'pending_pre_selection_descriptors':{}}
config_ref=retain('configuration.resolved.json',config)
decl={'schema':'promotion_v13_initial_physical_selection_declaration_v1','input_refs':dict(sorted(pins.items())),'file_count':len(pins),'generated_history':None,'binding_recorded_utc':None,'physical_bytes':None,'exact_payload_contents_hashed':False,'payload_stat_census_performed':False,'all_later_controls_counted':False,'complete_phase_budget_admitted':False,'concrete_runtime_binding_emitted':False,**false}
decl_ref=retain('declaration.json',decl)
total=0;largest=0;envelope=0
for p in sorted(pins):
 size=rows[p]['size'];envelope=max(envelope,total+2*size);total+=size;largest=max(largest,size)
census={'schema':'promotion_v13_source_resolution_advisory_stat_census_v1','rows':rows,'file_count':len(pins),'physical_bytes':total,'largest_leaf_bytes':largest,'sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes':envelope,'exact_selected_payload_hashes_verified':False,'selected_nonmetadata_payload_contents_read':False,'whole_map_identity_or_current_absence_accepted':False,'generated_history_and_later_controls_counted':False,'final_phase_budget_admitted':False,'python_heap_or_rss_bound_proved':False,'runtime_admission':False,**false}
census_ref=retain('stat-census.json',census)
provenance={'schema':'promotion_v13_source_resolution_observation_v1','recorded_utc':'2030-01-01T00:00:00+00:00','driver':ns['DRIVER'],'outputs':{'configuration.resolved.json':config_ref,'declaration.json':decl_ref,'stat-census.json':census_ref},'selection_exactly_as_returned_by_reviewed_planner':True,'source_and_config_provenance_do_not_select_themselves':True,'concrete_runtime_binding_emitted':False,'complete_phase_budget_admitted':False,'physical_identity_or_current_absence_accepted':False,'generated_history_or_binding_timestamp_emitted':False,**false}
provenance_ref=retain('provenance.json',provenance)
obs={'schema':'promotion_v13_initial_selection_root_source_observation_v1','issuer':'root','source_observation_checked':True,'blocking_findings':[],'recorded_utc':'2030-01-01T00:00:00+00:00','provenance':provenance_ref,'configuration':config_ref,'declaration':decl_ref,'stat_census':census_ref,'driver_root_source_review':root_ref,'independent_source_review':peer_ref,'checked_files':{r['path']:r['sha256']for r in [provenance_ref,config_ref,decl_ref,census_ref,root_ref,peer_ref]},'input_count':len(pins),'physical_bytes_stat_only':total,'payload_hashes_reverified':False,'runtime_admission':False,**false}
obs_ref=retain('root-observation.json',obs)
parameters={'schema':'promotion_v13_held_binding_parameters_v1','source_observation':obs_ref,'recorded_utc':'2030-01-01T00:00:01+00:00','root_confirms_complete_serial_history':True,'prefix':ns['FIXED']['prefix'],**false}
binding_raw,companion_raw,report=ns['build_records'](parameters,metadata)
binding=json.loads(binding_raw);companion=json.loads(companion_raw)
yes(set(binding)==ns['BINDING_FIELDS'],'17binding fields remain')
yes({k for k in binding if not ns['same'](binding[k],fixed['base'][k])}==ns['CHANGED'],'exactly five binding fields changed')
yes(binding['input_refs']==pins,'no initial selection addition or pruning')
yes(binding['archive_representation']==rep,'exact normalized parts relation')
yes(binding['post_disposition_jobs']==jobs and binding['all_known_control_pids']==controls,'exact13job/68control support')
yes(companion['leaders']==leaders and companion['prior_eleven_job_fields_preserved']is True and companion['prior_585_leaders_preserved']is True,'complete704leader companion and prior conservations')
yes(companion['binding']=={'path':ns['D']+'/boundary-bindings.draft.json','sha256':hashlib.sha256(binding_raw).hexdigest()},'companion binds exact proposed binding bytes')
yes(companion['root_history_issued']is False and companion['complete_for_future_admission']is False,'source companion never issues history')
yes(report['actual_binding_written']is False and report['archive_bytes_read_or_decoded']is False and report['runtime_admission']is False,'conservation report preserves scope')
yes(not F.exists(),'fictional metadata files not created')
yes(binding_raw==ns['build_records'](parameters,metadata)[0],'pure deterministic proposed binding bytes')
# Root-requested counterexamples are rehashed fictional metadata, not corruption.
old_source=H/'build.py';old_raw=old_source.read_bytes()
assert hashlib.sha256(old_raw).hexdigest()=='17851ed1537b321355c46613b0cebf4664dcb7792ed68116a4877cda695b060f'
old_ns={'__name__':'_retained_old_binding_fixture','__file__':str(old_source)}
exec(compile(old_raw,str(old_source),'exec'),old_ns)
yes(old_ns['build_records'](parameters,metadata)==(binding_raw,companion_raw,report),'selected02 positive bytes identical to retained01')
for index,(field,value,label)in enumerate([('blocking_findings',['explicit fictional blocker'],'nonempty root observation blockers'),('recorded_utc','2030-01-01T00:00:02+00:00','binding predates root observation')]):
 changed=copy.deepcopy(obs);changed[field]=value;changed_raw=ns['encode'](changed)
 changed_ref=ref(F/('root-observation-mutation-'+str(index)+'.json'),changed_raw)
 changed_metadata=dict(metadata);changed_metadata[changed_ref['path']]=changed_raw
 changed_parameters=copy.deepcopy(parameters);changed_parameters['source_observation']=changed_ref
 old_proposed=old_ns['build_records'](changed_parameters,changed_metadata)
 yes(type(old_proposed[0])is bytes and old_proposed[2]['actual_binding_written']is False,'retained01 accepts rehashed '+label)
 no(lambda p=changed_parameters,m=changed_metadata:ns['build_records'](p,m),'selected02 rejects rehashed '+label)
for key,value,label in [('root_confirms_complete_serial_history',False,'missing current root assertion'),('recorded_utc','2020-01-01T00:00:00+00:00','stale proposed timestamp'),('recorded_utc','2030-01-01T00:00:01','naive proposed timestamp'),('execution_authorization',True,'source execution authority'),('full_port_complete',True,'invented full completion')]:
 bad=copy.deepcopy(parameters);bad[key]=value
 no(lambda bad=bad:ns['build_records'](bad,metadata),label)
corrupt=dict(metadata);corrupt[ns['FIXED']['parts']['path']]+=b' '
no(lambda:ns['build_records'](parameters,corrupt),'changed pinned parts metadata bytes')
missing=dict(metadata);del missing[obs_ref['path']]
no(lambda:ns['build_records'](parameters,missing),'missing explicit root observation')
for raw in (b'{"x":1,"x":2}',b'1e999',b'NaN'):
 no(lambda raw=raw:ns['strict'](raw),'strictJSON refusal '+raw.decode())
for node in ast.walk(ast.parse(SOURCE.read_text())):
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Attribute):
  yes(node.func.attr not in {'read_bytes','read_text','open','stat','lstat','now','create_owner','make_provider','summary','accounting'},'no operational call '+node.func.attr)
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Name):
  yes(node.func.id not in {'open','exec','eval'},'no operational builtin '+node.func.id)
result={'schema':'promotion_v13_binding_source_author_checks_v1','source':ref(SOURCE,SOURCE.read_bytes()),'check_count':len(checks),'checks':checks,'fixed_historical_metadata_inputs':ns['FIXED'],'fictional_selection_count':len(pins),'fictional_binding_conservation':report,'candidate_binding_bytes_saved':False,'candidate_history_bytes_saved':False,'actual_root_observation_used':False,'actual_archive_payloads_read':False,'actual_history_issued':False,**false}
with (H/'source-checks-v2.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'candidate_binding_bytes_saved':False,'actual_root_observation_used':False,'full_port_complete':False},sort_keys=True))
