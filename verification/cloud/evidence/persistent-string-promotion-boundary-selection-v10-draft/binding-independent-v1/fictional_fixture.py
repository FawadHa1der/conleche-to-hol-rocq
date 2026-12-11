"""Independent in-memory eight-leaf binding fixture; no I/O or publication."""
import copy,hashlib,json
def fictional_fixture(ns,historical_metadata,known,mutator=None):
 metadata=dict(historical_metadata);documents={};refs={}
 fixed={name:json.loads(metadata[ref['path']])for name,ref in ns['FIXED'].items()}
 pins={};rows={}
 for item in fixed['parts']['parts']:
  path=ns['FIXED']['parts']['path'].rsplit('/',1)[0]+'/'+item['name']
  pins[path]=item['sha256'];rows[path]={'declared_sha256':item['sha256'],'size':item['bytes'],'lstat_snapshot':{'size':item['bytes']}}
 for ref in known.values():
  path,sha=ref['path'],ref['sha256'];pins[path]=sha
  size=len(metadata[path]);rows[path]={'declared_sha256':sha,'size':size,'lstat_snapshot':{'size':size}}
 fictive=ns['D']+'/binding-independent-v1/FICTIONAL_SELECTED_LEAF_NOT_CREATED'
 pins[fictive]=hashlib.sha256(b'').hexdigest();rows[fictive]={'declared_sha256':pins[fictive],'size':0,'lstat_snapshot':{'size':0}}
 flags={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 def hold(name,value):
  if mutator is not None:mutator(name,value)
  documents[name]=copy.deepcopy(value)
  raw=(json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
  path=ns['D']+'/binding-independent-v1/FICTIONAL_METADATA_NOT_CREATED/'+name+'.json'
  ref={'path':path,'sha256':hashlib.sha256(raw).hexdigest()};metadata[path]=raw;refs[name]=ref
  return ref
 peer=hold('peer',{'source_review_passed':True,'blocking_findings':[],'checked_files':{ns['DRIVER']['path']:ns['DRIVER']['sha256']},**flags})
 root=hold('root',{'issuer':'root','source_review_passed':True,'blocking_findings':[],'independent_source_review':peer,'checked_files':{ns['DRIVER']['path']:ns['DRIVER']['sha256']},'recorded_utc':'2031-01-01T00:00:00+00:00',**flags})
 config=hold('config',{'schema':'persistent_string_promotion_selection_v10_held_configuration_v1','known_source_anchors':copy.deepcopy(known),'pending_pre_selection_descriptors':{}})
 decl=hold('declaration',{'schema':'promotion_v13_initial_physical_selection_declaration_v1','input_refs':dict(sorted(pins.items())),'file_count':len(pins),'physical_bytes':None,'generated_history':None,'binding_recorded_utc':None,'exact_payload_contents_hashed':False,'payload_stat_census_performed':False,'all_later_controls_counted':False,'complete_phase_budget_admitted':False,'concrete_runtime_binding_emitted':False,**flags})
 total=0;largest=0;peak=0
 for path in sorted(pins):
  size=rows[path]['size'];peak=max(peak,total+2*size);total+=size;largest=max(largest,size)
 census=hold('census',{'schema':'promotion_v13_source_resolution_advisory_stat_census_v1','rows':copy.deepcopy(rows),'file_count':len(pins),'physical_bytes':total,'largest_leaf_bytes':largest,'sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes':peak,'exact_selected_payload_hashes_verified':False,'selected_nonmetadata_payload_contents_read':False,'whole_map_identity_or_current_absence_accepted':False,'generated_history_and_later_controls_counted':False,'final_phase_budget_admitted':False,'python_heap_or_rss_bound_proved':False,'runtime_admission':False,**flags})
 provenance=hold('provenance',{'schema':'promotion_v13_source_resolution_observation_v1','recorded_utc':'2031-01-01T00:30:00+00:00','driver':copy.deepcopy(ns['DRIVER']),'outputs':{'configuration.resolved.json':config,'declaration.json':decl,'stat-census.json':census},'selection_exactly_as_returned_by_reviewed_planner':True,'source_and_config_provenance_do_not_select_themselves':True,'concrete_runtime_binding_emitted':False,'complete_phase_budget_admitted':False,'physical_identity_or_current_absence_accepted':False,'generated_history_or_binding_timestamp_emitted':False,**flags})
 observation=hold('observation',{'schema':'promotion_v13_initial_selection_root_source_observation_v1','issuer':'root','recorded_utc':'2031-01-01T01:00:00+00:00','source_observation_checked':True,'blocking_findings':[],'provenance':provenance,'configuration':config,'declaration':decl,'stat_census':census,'driver_root_source_review':root,'independent_source_review':peer,'checked_files':{ref['path']:ref['sha256']for ref in [provenance,config,decl,census,root,peer]},'input_count':len(pins),'physical_bytes_stat_only':total,'payload_hashes_reverified':False,'runtime_admission':False,**flags})
 parameters={'schema':'promotion_v13_held_binding_parameters_v1','source_observation':observation,'recorded_utc':'2031-01-01T02:00:00+00:00','root_confirms_complete_serial_history':True,'prefix':copy.deepcopy(ns['FIXED']['prefix']),**flags}
 return {'metadata':metadata,'parameters':parameters,'documents':documents,'references':refs,'pins':pins,'rows':rows,'fixed':fixed}
