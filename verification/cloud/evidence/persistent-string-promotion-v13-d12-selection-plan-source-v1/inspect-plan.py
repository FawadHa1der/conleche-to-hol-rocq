#!/usr/bin/env python3
"""Bounded metadata/AST D12 plan; no planner/driver/provider execution."""
from pathlib import Path
import ast,hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
O=E/'persistent-string-promotion-v13-d12-selection-plan-source-v1'
anchors={
 'planner':(D/'assembler-source-v1/planner.draft04.py','0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194'),
 'driver':(D/'selection-resolution-source-v1/resolve.draft04.py','780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'),
 'configuration':(D/'source-resolution-observation-v1/configuration.resolved.json','1d47ddd19af8d8aacbdc5465e6a2eed2797fe0e27140be6a7218f1d43e75fa46'),
 'template':(D/'configuration.pending.json','de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865'),
 'declaration':(D/'source-resolution-observation-v1/declaration.json','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447'),
 'role':(D/'role-static-contract-v1/contract-v1.json','26835a71806d796e19f684fa26e642ab660fa74d0637ace97c3f94f141801fa2'),
 'binder':(D/'binding-source-v1/build.draft03.py','696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'),
 'capture':(E/'persistent-string-promotion-boundary-preparation-source-v10/prepare.py','78f0b3b4eb7cdfa012a45ffc15b0eb14be448e389ceaaf38d9f003f648748214'),
 'capture_builder':(D/'capture-packet-source-v1/build.draft02.py','7b40531d5445c4c939c22c758629506cfa33a8642daa57c6db42ce89bcc7e4b3'),
 'downstream':(E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py','3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f'),
 'MAT8':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
 'MAT9_API':(E/'persistent-string-promotion-v13-g7-mat9-retarget-source-v1/api-contract.json','bd15b830be8249a5d4d427d4a51eaa8380bb325b0ecb474feb1df60a078da495'),
 'four_placement':(E/'persistent-string-promotion-v13-g7-coherent-route-root-v1/generation.json','b9db2f3829c68602b3b97d4b02b131392dadbaadedbeb57ca334917fa1316a98'),
 'combined_issuance':(E/'persistent-string-promotion-v14-combined-source-root-v1/generation.json','a88af8205d026fecd69ca5acd4a5d1afbe5cc6e844c29070bdd180628f6af2a8'),
 'combined_root':(C/'persistent-string-promotion-recovery-root-source-review-v14.json','016f45ba49d0d52f9a37f38be1aec2abfd306eefe80a3af11d7546b9be7a1540'),
 'combined_peer':(C/'persistent-string-promotion-recovery-independent-source-review-v14.json','84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010'),
}
pins={};raws={};docs={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path,h):
 raw=path.read_bytes();assert sha(raw)==h,str(path)
 pins[str(path)]={'sha256':h,'bytes':len(raw)};return raw
def doc(ref):return json.loads(read(Path(ref['path']),ref['sha256']))
for name,(path,h) in anchors.items():
 raws[name]=read(path,h)
 if path.suffix=='.json':docs[name]=json.loads(raws[name])
 else:ast.parse(raws[name])
cfg=docs['configuration'];template=docs['template'];decl=docs['declaration'];known=cfg['known_source_anchors'];pending=cfg['pending_pre_selection_descriptors'];rows=cfg['explicit_source_map_closures']
assert len(known)==36 and len(pending)==6 and len(rows)==10
assert set(cfg)==set(template) and all(cfg[k]==template[k] for k in cfg if k!='pending_pre_selection_descriptors')
assert all(v is None for v in template['pending_pre_selection_descriptors'].values())
assert decl['file_count']==15721 and decl['physical_bytes'] is None
projection=doc(known['base_projection']);policy=doc(known['policy'])
base=projection['physical_input_refs'];assert len(base)==15311 and base==policy['required_physical_base']
assert len(policy['G7']['selected_logical_obligations'])==1528 and len(policy['whole_representations'])==2
review_slots=['downstream_component_peer','downstream_component_root','selection_assembler_source_peer','selection_assembler_source_root']
def merge(target,addition):
 for p,h in addition.items():assert p not in target or target[p]==h;target[p]=h
old_union={};terms=[]
def term(label,mapping):merge(old_union,mapping);terms.append({'role':label,'pairs':len(mapping)})
term('base15311',base)
term('known36',{r['path']:r['sha256'] for r in known.values()})
term('pending6',{r['path']:r['sha256'] for r in pending.values()})
map_records={}
for row in rows:
 assert row['descriptor']==known[row['role']] and row['field']=='checked_files'
 value=doc(row['descriptor']);assert value[row['required_pass_field']] is True
 assert len(value['checked_files'])==row['declared_count']
 map_records[row['role']]=value;term(row['role']+'.checked_files',value['checked_files'])
for role in review_slots:
 value=doc(pending[role]);assert value['source_review_passed'] is True
 map_records[role]=value;term(role+'.checked_files',value['checked_files'])
term('old_template',{str(anchors['template'][0]):anchors['template'][1]})
assert old_union==decl['input_refs'] and len(old_union)==15721
active_roles=['source_plan','combined_source_root','combined_source_peer','materializer','materializer_root','materializer_peer']
aliases={'retained_D11_'+role:known[role] for role in active_roles}
aliases['retained_D11_root_paths_proposal']=known['root_paths_proposal']
for role in ['selection_assembler_source','selection_assembler_source_peer','selection_assembler_source_root','role_specific_pre_selection_static_contract']:
 aliases['retained_D11_'+role]=pending[role]
aliases['retained_D11_selection_contract']={'path':str(anchors['template'][0]),'sha256':anchors['template'][1]}
assert len(aliases)==12 and not(set(aliases)&set(known))
preserved_rows=[]
for row in rows:
 copy=dict(row)
 if row['role'] in ['combined_source_root','combined_source_peer','materializer_root','materializer_peer']:
  copy['role']='retained_D11_'+row['role']
 preserved_rows.append(copy)
old_planner_rows=[]
for role in ['selection_assembler_source_peer','selection_assembler_source_root']:
 old_planner_rows.append({'role':'retained_D11_'+role,'descriptor':pending[role],'field':'checked_files','required_pass_field':'source_review_passed','declared_count':len(map_records[role]['checked_files'])})
new_rows=[{'role':r,'descriptor':None,'field':'checked_files','required_pass_field':'source_review_passed','declared_count':901 if r=='combined_source_root' else 900 if r=='combined_source_peer' else None} for r in ['combined_source_root','combined_source_peer','materializer_root','materializer_peer']]
assert len(preserved_rows+old_planner_rows+new_rows)==16
# Algebraic carrier proof: every old term is represented by a retained row,
# alias, unchanged anchor or reused pending downstream role; no old declaration
# bytes are given to the planner and no partial future map is manufactured.
carrier={};merge(carrier,base)
for role,ref in known.items():merge(carrier,{ref['path']:ref['sha256']})
for ref in aliases.values():merge(carrier,{ref['path']:ref['sha256']})
for role in ['downstream_component_peer','downstream_component_root']:
 ref=pending[role];merge(carrier,{ref['path']:ref['sha256']});merge(carrier,map_records[role]['checked_files'])
for row in rows:merge(carrier,map_records[row['role']]['checked_files'])
for role in ['selection_assembler_source_peer','selection_assembler_source_root']:merge(carrier,map_records[role]['checked_files'])
assert carrier==old_union and str(anchors['declaration'][0]) not in carrier
placement=docs['four_placement'];assert placement['actual_source_files_written']==4 and placement['actual_source_bytes_written']==751528
current_refs={p:{'path':p,**pin} for p,pin in placement['actual_outputs'].items()}
for name in ['combined_root','combined_peer']:
 path,h=anchors[name];current_refs[str(path)]={'path':str(path),'sha256':h,'bytes':len(raws[name])}
assert len(current_refs)==6 and not(set(current_refs)&set(old_union))
assert docs['combined_root']['independent_source_review']=={'path':str(anchors['combined_peer'][0]),'sha256':anchors['combined_peer'][1]}
assert len(docs['combined_root']['checked_files'])==901 and len(docs['combined_peer']['checked_files'])==900
for name in ['combined_root','combined_peer']:assert docs[name]['source_review_passed'] is True and docs[name]['proof_acceptance'] is docs[name]['full_port_complete'] is False
current_plan=next(pin for p,pin in current_refs.items() if p.endswith('persistent-string-promotion-launcher-candidate-v14.json'))
active_parameters={
 'source_plan':{'path':current_plan['path'],'sha256':current_plan['sha256']},
 'combined_source_root':{'path':str(anchors['combined_root'][0]),'sha256':anchors['combined_root'][1]},
 'combined_source_peer':{'path':str(anchors['combined_peer'][0]),'sha256':anchors['combined_peer'][1]},
 'materializer':None,'materializer_root':None,'materializer_peer':None,
}
assert sum(p['bytes'] for p in current_refs.values())==1022743
report={
 'schema':'promotion_v13_D12_conserved_selection_source_plan_v1','checked_source_metadata':pins,
 'source_only_plan_passed':True,'old_selection_terms':terms,
 'retained_old_selection':{'count':15721,'old_declaration':{'path':str(anchors['declaration'][0]),'sha256':anchors['declaration'][1]},'metadata_union_reconstructed_exactly':True,'symbolic_carrier_union_equals_all_old_pairs':True,'old_declaration_selected_as_payload':False},
 'planned_known_anchor_count':48,'planned_explicit_shallow_map_count':16,'planned_pending_descriptor_count':6,
 'active_semantic_roles':active_roles,'active_role_parameters':active_parameters,'new_D11_historical_aliases':aliases,
 'retained_old_shallow_map_rows_with_four_role_labels_changed':preserved_rows,
 'retained_old_D11_planner_review_rows':old_planner_rows,'additional_current_map_roles_pending_concrete_binding':new_rows,
 'root_paths_proposal_parameter':None,'new_template_descriptor':None,'new_planner_source_root_peer_descriptors':None,'new_role_contract_descriptor':None,
 'known_new_runtime_source_records':current_refs,'known_new_runtime_record_count':6,'known_new_runtime_record_bytes':1022743,
 'pending_new_role_obligations':['MAT9 source,actual source root,actual source peer (three descriptors and exact shallow checked maps).','New root path proposal,held template,planner source,planner root,planner peer,root role contract (six static role descriptors); each new path and hash must be concretely bound and conflict-checked.'],
 'future_selected_count':None,'future_selected_bytes':None,'future_binding_H_Q_or_sessions':None,
 'planner_generation_contract':['Copy planner04 with only its TEMPLATE descriptor retargeted to a fresh reviewed D12 pending template; conserve functions, JSON duplicate rejection, metadata caps,forbidden-path logic,all conflict checks,and one history-slot reservation.','In new configuration keep original semantic names for the six current plan/combined/MAT roles; preserve displaced pairs via the twelve distinct D11 aliases. Existing previous_selection_* aliases refer toD10 and must not be overwritten.','Replace root_paths_proposal with the actual new proposal while retaining old proposal under its alias. Keep old projection/policy/logical obligations/history constants/phase equations/limits unchanged.','Retain ten old map authorities; rename only four role labels to their D11 aliases. Append four actual current combined/MAT authorities and two old D11 planner authorities. Every map row has exactcount,field,passflag and descriptor.','Keep six template pending slots null. Current downstream source/reviews remain exact existing pairs; resolve new planner source/root/peer and root role contract only after reviewed generation.','An offline builder/root reviewer authenticates old declaration and requires every old15721 pair in the actual new derived map before any stat census. Do not pass that declaration through planner.raw/doc,known anchors or runtime checked maps merely as provenance.'],
 'driver_retarget_contract':['Retarget only D to chosenD12,TEMPLATE to exactnew template,and FIXED selection_assembler_source/root/peer descriptors; reuse downstream two descriptors. Conserve all functions and root-role schema.','CLI remains fixedPython -I -B DRIVER EXPECTED_DRIVER_SHA ROLE_PATH ROLE_SHA OUTPUT_DIRECTORY; all future driver/role hashes and output path are unresolved here.','Root alone may run the reviewed driver after actual source peer/root clearance and role contract. It authenticates finite source metadata, invokes only the pinned pure planner,then performs one advisory lstat census over the exact planner map; no selected payload content hashing.','Require fresh dedicated direct-child source-resolution-observation output and no overlap withselected inputs; preserveexclusive writes and exactsource-return provenance. Driver-sideadditions or inventedcounts are forbidden.'],
 'binding_capture_retarg_required':['Binder current chronology loop reads known_source_anchors combined_source_root/peer andmaterializer_root/peer by their original names (161–163). Those names must resolve actualnew records, not retainedold aliases.','New binder points to newdriver observation/sourceclearances and newD12 output names; its thirteenjobs,704leaders,68controls,representation and all other field comparisons remain exact. Actual root completeness assertion and UTC come later.','Capturepacket currently loads downstream PARAMETERS.known.json containing MAT8 dependencies. Newcomposition must supply fresh materializer/MATroot/MATpeer parameters explicitly; D12config alone doesnotretargetthese frozenparameters.','Capturepacket requires MATsource andMATroot exactpairs,summarysource/policy inSC; preserve this selected-runtime check and whole shallow source-map obligations.','Keep MAT9 OUTPUT/HISTORY/GATE destinations at existingboundary-bindings-v10 per its API contract; D12/capture12/source11/launch12/request12 names are only proposed untilrootselects the new path proposal.'],
 'source_review_schema_contracts':{
  'MAT_combined_root':'MAT.source_closure requires exactclosed10 fields and persistent_string_promotion_recovery_root_source_review_v13,issuer root,pass true,emptyblockers,root/peerdescriptorjoin,falseproof/authority flags andcomplete checkedmap; keepsemanticV13.',
  'capture_MAT_root':'prepare.source_review114–117 requiresissuer root,source_review_passed true,blocking_findings[],prooffullfalse,checked_filescontainingexactMATsource; request_chronologyusesrecorded_utc. Thisreader doesnot compare MATreview schema string.',
  'planner_MAT_reviews':'_clearance requires passedfield,true,falseproof/full/authorization andexplicitchecked_files; exactmapcounts anddescriptorscome fromnewfixedtemplate. No implicitrecursive audit expansion.',
  'keep_runtime_schemas':['persistent_string_promotion_selection_v10_held_configuration_v1','promotion_v13_initial_physical_selection_declaration_v1','promotion_v13_source_resolution_advisory_stat_census_v1','promotion_v13_role_pre_selection_static_contract_v1','persistent_string_promotion_v8_boundary_bindings_v1','persistent_string_promotion_v13_boundary_preparation_v1','persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'],
 },
 'initial_capture_admission_remaining':['Actual MAT9source/root/peer pins and allcurrent source joins,concrete new48/16/6 template/planner/driver/rootrole reviews.','Pure newdeclaration with exactold15721 subset comparator; root-onlyfresh source/stat census and necessarycount/leaf/aggregate/providerchecks.','Fresh reviewed identity-width observation,exactnewbinding/historycompanion,generatedheldcapture/terminal/request/confirmer sources andconcretepeer/rootclearances.','Re-derived SC+H,H/Q,rawB,lifetimes/rowserializer/metadata encodings underactualnewcount/path/widthpremises; no wholeheap/RSS claim.','Quiescedwriters,freshissuer11GiBheadroom/4GiBdisk gates,exactrequest/preflight andactualtwopasscapture; no admission beforeactualacceptancechecks.'],
 'final_U_K_R_obligations':['U must contain exactactualSC andH plus reviewedcapture/scan/source/controlclosure,withconflict-checked identicalpairunion andexplicitshallowrootmaps.','Include actualcapture outputs/acceptance andwhole checkedmap,directlaunchdirectoryfullmembership,request/outcome/metadata/sourcearguments,exactsource/template/terminal/issuer/confirmer controls where concrete readers require them.','Include actualfreshabsenceactivation,rawscan/outcome/acceptance andcompletecheckedmap/directlaunchdirectory; countactual process rows andterminal bytes,not an inventedemptyresult.','Bind allconcreteboundary/writer/capsule/control descriptors andany selected extra_review_maps; noautomaticofflinebuilder,statprovenance,authoringledger orrecursive archive expansion.','Recompute exactK(U),R(U unionK),countslots andbytecostsincludingallpath/hashmaprepetition andrawbuffer/serializer overlap; preserve2GiB/I/W/D/leaf/count caps.','Oldv10 known-U/K/R residual1,271,281B ishistoricalonly. CurrentfullU/K/R,mapwidths,newcontrolbytes andfeasibility remainunresolved.'],
 'phase_equations':cfg['phase_equations'],'unchanged_limits':cfg['limits'],
 'D12_sources_or_configuration_emitted':False,'physical_payload_scan_or_stat_performed':False,'canonical_sources_written':False,
 'planner_driver_provider_capture_guard_or_proof_executed':False,'execution_authorization':False,'runtime_admission':False,
 'initial_stage_admitted':False,'final_phase_admitted':False,'complete_runtime_closure_or_final_fit_claimed':False,'proof_acceptance':False,'full_port_complete':False,
}
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with (O/'selection-plan-v1.json').open('xb') as f:f.write(raw)
print(json.dumps({'plan_sha256':sha(raw),'plan_bytes':len(raw),'source_metadata_pins':len(pins),'old_map_exact':len(old_union),'known48':48,'maps16':16,'pending6':6,'actual_new_six_records_bytes':1022743,'MAT9_descriptor':None,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
