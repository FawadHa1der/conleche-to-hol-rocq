"""Additively derive an inert combined-source generator; never execute its output."""
import hashlib,pathlib
H=pathlib.Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13')
P=H/'integration/build-combined-source.py'
raw=P.read_bytes();assert hashlib.sha256(raw).hexdigest()=='4b7483616920706b899e0970908f0aafcbd7fab39cc92238a1100c0a3a864254'
s=raw.decode()
def change(old,new):
    global s
    assert s.count(old)==1,(old[:100],s.count(old))
    s=s.replace(old,new,1)
change('import ast,copy,hashlib,json,re','import ast,copy,hashlib,json,re,sys')
change("migration=raw(H/'migration/draft02/source_migration_v13.draft.py'", "assert len(sys.argv)==2,'explicit frozen source descriptor parameters'\nparameters_ref=ref(sys.argv[1]);parameters=doc(parameters_ref['path'],parameters_ref['sha256'])\nassert set(parameters)=={'helper','helper_manifest','helper_freeze','helper_peer','provider_manifest','provider_freeze','provider_peer'}\nfor value in parameters.values():\n assert type(value)is dict and set(value)=={'path','sha256'}\n raw(value['path'],value['sha256'])\nmigration=raw(H/'migration/draft02/source_migration_v13.draft.py'")
change("helper=raw(H/'routes/recovery_operational_v13.draft03.py','101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6').decode()", "helper=raw(parameters['helper']['path'],parameters['helper']['sha256']).decode()")
change("plan['accepted_design']['metadata_count']['final_selected_physical_closure_still_required']=True", """plan['accepted_design']['metadata_count']['final_selected_physical_closure_still_required']=True
representation_sources=hc['V13_REPRESENTATION_SOURCES']
policy=doc(representation_sources['policy']['path'],representation_sources['policy']['sha256'])
assert policy['schema']=='promotion_v13_closed_historical_representation_policy_v1' and policy['status']=='HELD_SOURCE_ONLY'
logical_wholes={p:v['whole']['sha256'] for p,v in policy['whole_representations'].items()}
assert logical_wholes=={str(E/'hol-completed-audit-failure-preserved-v1/whole-failed-audit-generation.tar.gz'):'3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05',str(E/'hol-remaining100-success-preserved-v1/whole-successful-producer-and-auditor.tar.gz'):'d15b190d7c044fce204a8f98098e54c5a2d188a3f89912294ac73a829f993308'}
assert not (set(logical_wholes)&set(plan['source_inputs'])),'prior source controls cannot silently contain represented whole payloads'
plan['historical_representation']={'sources':representation_sources,'logical_whole_refs':logical_wholes,
 'source_clearance_context':parameters,'current694_and_original583_physical_reads_unchanged':True,
 'physical_file_limit':16384,'physical_leaf_byte_limit':256*2**20,'aggregate_byte_limit':2*2**30,
 'logical_evidence_obligations_removed':False,'current_identity_claimed_for_represented_inputs':False,
 'final_physical_closure_and_all_phase_allocation_checks_required':True,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
plan['accepted_design']['historical_representation']='Exact two HOL whole archives represented by all six authenticated ordered parts, and seven closed G7 digest-only maps after whole-archive verification. Every logical path/hash and all raw JSON reads preserved; current694/original583 remain physical. One shared owner, stage-specific allocation accounting, unchanged caps.'
plan['accepted_design']['actual_boundary_output_path']=str(E/'persistent-string-promotion-boundary-bindings-v10')
plan['accepted_design']['historical_v8_recipe_boundary_proposal_preserved']=True""")
change(" assert type(value)is dict and set(value)=={'path','sha256'} and re.fullmatch('[0-9a-f]{64}',value['sha256']);plan['source_inputs'][value['path']]=value['sha256']", " assert type(value)is dict and set(value)=={'path','sha256'} and re.fullmatch('[0-9a-f]{64}',value['sha256'])\n assert value['path'] not in logical_wholes,'logical historical whole cannot become physical source control'\n plan['source_inputs'][value['path']]=value['sha256']")
change(" if p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt','.v'):put(value)", " if value['path'] in logical_wholes:\n  assert logical_wholes[value['path']]==value['sha256'],'exact historical whole declaration only'\n else:\n  if p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt','.v'):put(value)\nfor value in [parameters_ref,*parameters.values(),*representation_sources.values()]:put(value)")
change("outputs={mpath:migration.encode(),hpath:helper.encode(),ppath:pbytes,opath:outer.encode(),gpath:guard.encode()}", """template=doc(E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
assert len(template['argv'])==9 and template['argv'][8] is None
template['schema']='persistent_string_promotion_v13_guard_dispatch_template_v1'
template['guard']={'path':str(gpath),'sha256':gsha};template['outer']={'path':str(opath),'sha256':osha}
template['argv'][5]=str(gpath);template['argv'][6]=gsha
template['argv'][7]=str(E/'persistent-string-promotion-boundary-bindings-v10/root-one-shot-gate.json')
assert template['actual_gate']is None and template['actual_command_request']is None
outputs={mpath:migration.encode(),hpath:helper.encode(),ppath:pbytes,opath:outer.encode(),gpath:guard.encode(),H/'guard-command-template.json':encode(template)}""")
out=pathlib.Path(__file__).parent/'build-combined-source.py'
with out.open('x')as f:f.write(s)
print({'path':str(out),'sha256':hashlib.sha256(s.encode()).hexdigest(),'execution_authorization':False})
