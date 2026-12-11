"""Pure held source transforms. No filesystem reads/writes or operational entrypoint."""
import ast
import hashlib
import json
import re
from pathlib import PurePosixPath

ROOT='/workspace/conleche-to-hol-rocq'
C=ROOT+'/verification/cloud'
E=C+'/evidence'
BASELINES={
 'preparation':(E+'/persistent-string-promotion-boundary-preparation-source-v8/acceptance/confirm-preparation.candidate.py','893755baaf13201d03f4cf7f902e4bb3447304683a4ebe7625507cd2ba08a494'),
 'writer_post':(E+'/persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py','33b6796d7771e5747cf3486bcc0d6de2deeac353d5d5525d1027e03c2b506cde'),
}
SUMMARY_SOURCE={'path':E+'/persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py','sha256':'016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277'}
SUMMARY_POLICY={'path':E+'/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json','sha256':'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'}
SUMMARY_ROOT={'path':C+'/persistent-string-promotion-historical-representation-summary-root-source-review-v1.json','sha256':'f7fb73d7aaa96a0d03bf0e573c30d61a9351056920b987908644799b2be15fa3'}
SUMMARY_PEER={'path':E+'/persistent-string-promotion-historical-representation-summary-independent-v1/review.json','sha256':'d4ad5befe7a6777378e8b7f9d7be679640d488f56b2be95cf04128d92fadf2ca'}
SESSIONS=[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]
OLD_SESSIONS=[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
PREPARATION_PATHS={'root_launch','attempt','capture_source_directory','destination','request','binding','selected_history','acceptance_contract','acceptance_output'}
PREPARATION_DESCRIPTORS={'capture_source','command_template','terminal_contract','binding','selected_history','acceptance_contract'}
POST_PATHS={'self','output','acceptance','collection'}
POST_DESCRIPTORS={'writer','writer_root_review','command_template','guard_command_template','terminal_contract'}
FRAGMENT_NAMES={'summary_need','load_metadata_summary','authenticated_inventory_sizes','validate_initial_preparation_summary','validate_writer_summary_metadata'}
FRAGMENT_SHA='784a426b80e929e9554fbf0cc4827f6732cc8326332ad5e47675132a45fa6b9d'
CURRENT_BASE_SHA='e55c532da9da153825248d02c80478427d6ef4925880c66855af93b093652d96'


def need(value,message):
    if not value:raise ValueError(message)


def digest(raw):return hashlib.sha256(raw).hexdigest()


def path(value):
    need(type(value)is str and value.startswith(C+'/')and str(PurePosixPath(value))==value and '..'not in PurePosixPath(value).parts and '\x00'not in value and '\\'not in value,'explicit canonical cloud source path')
    need(all(part!='.env'and not part.endswith('.env')for part in PurePosixPath(value).parts),'non-environment source path')
    return value


def descriptor(value):
    need(type(value)is dict and set(value)=={'path','sha256'},'exact pending descriptor completed')
    path(value['path']);need(type(value['sha256'])is str and re.fullmatch('[0-9a-f]{64}',value['sha256'])is not None,'explicit concrete descriptor digest')
    return value


def parameters(role,value,metadata):
    need(role in BASELINES,'closed consumer role')
    need(type(value)is dict and set(value)=={'schema','paths','descriptors','input_count','input_bytes',*FALSE},'exact held source parameter fields')
    need(value['schema']=='promotion_v13_core_metadata_consumer_parameters_v1'and all(value[k]is False for k in FALSE),'held source parameter schema and flags')
    paths=value['paths'];refs=value['descriptors']
    need(type(paths)is dict and set(paths)==(PREPARATION_PATHS if role=='preparation'else POST_PATHS),'exact role path slots')
    need(type(refs)is dict and set(refs)==(PREPARATION_DESCRIPTORS if role=='preparation'else POST_DESCRIPTORS),'exact role descriptor slots')
    for item in paths.values():path(item)
    need(type(metadata)is dict,'explicit retained source metadata bytes')
    docs={}
    for name,ref in refs.items():
        descriptor(ref);raw=metadata.get(ref['path'])
        need(type(raw)is bytes and len(raw)<=16*2**20 and digest(raw)==ref['sha256'],'exact bounded source descriptor bytes '+name)
        if name not in ('writer','capture_source'):docs[name]=json.loads(raw)
    if role=='preparation':
        count,total=value['input_count'],value['input_bytes']
        need(type(count)is int and 0<count<16384,'original count reserves generated history slot')
        need(type(total)is int and 0<total<=2*2**30,'explicit selected original byte census')
        expected={'capture_source':paths['capture_source_directory']+'/prepare.py','command_template':paths['capture_source_directory']+'/command-template.json','terminal_contract':paths['capture_source_directory']+'/terminal-collection-contract.json','binding':paths['binding'],'selected_history':paths['selected_history'],'acceptance_contract':paths['acceptance_contract']}
        for name,wanted in expected.items():need(refs[name]['path']==wanted,'exact preparation descriptor path '+name)
        binding,history,contract=docs['binding'],docs['selected_history'],docs['acceptance_contract']
        need(binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1'and len(binding['input_refs'])==count,'unchanged binding schema and selected original count')
        for implementation in (SUMMARY_SOURCE,SUMMARY_POLICY):need(binding['input_refs'].get(implementation['path'])==implementation['sha256'],'summary implementation belongs to selected physical binding')
        need(history['binding']==refs['binding']and history['jobs']==binding['post_disposition_jobs']and len(history['jobs'])==13,'complete selected thirteen-job binding')
        need(history['post_disposition_sessions']==SESSIONS and sorted(job['session_id']for job in history['jobs']if job['session_id']is not None)==SESSIONS and sum(job['session_id']is None for job in history['jobs'])==1,'twelve positive sessions and genuine null job')
        need(len(history['leaders'])==704 and history['control_pids']==sorted(binding['all_known_control_pids'])and len(history['control_pids'])==68,'frozen leader and control counts')
        need(contract['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and len(contract['exact_fields'])==24 and contract['future_record_path']==paths['acceptance_output'],'unchanged exact24-field acceptance contract')
        need(contract['history_path']==paths['destination']+'/post-disposition-history.json'and contract['preparation_result_path']==paths['destination']+'/preparation-result.json'and contract['tool_terminal_collection_path']==paths['root_launch']+'/tool-terminal-collection.json','exact preparation contract output paths')
        command,terminal=docs['command_template'],docs['terminal_contract']
        need(command['schema']=='persistent_string_promotion_boundary_preparation_command_template_v1'and len(command['argv'])==9 and command['argv'][-1]is None and command['argv'][5:8]==[refs['capture_source']['path'],refs['capture_source']['sha256'],refs['capture_source']['sha256']],'closed capture command template')
        need(terminal['collection_path']==paths['root_launch']+'/tool-terminal-collection.json'and terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'],'unchanged complete preparation terminal contract')
        for record in (binding,history,contract,command,terminal):need(record['proof_acceptance']is record['full_port_complete']is False,'source controls grant no proof authority')
    else:
        need(value['input_count']is None and value['input_bytes']is None,'writer census comes from actual complete inventory, never source estimates')
        review=docs['writer_root_review']
        need(review['source_review_passed']is True and review['blocking_findings']==[]and review['proof_acceptance']is review['full_port_complete']is False,'concrete writer root source clearance')
        need(review['checked_files'].get(refs['writer']['path'])==refs['writer']['sha256'],'root clearance covers exact writer')
        command=docs['command_template'];guard=docs['guard_command_template']
        need(len(command['argv'])==9 and command['argv'][-1]is None and command['argv'][5:8]==[refs['writer']['path'],refs['writer']['sha256'],refs['writer']['sha256']],'closed writer command template')
        need(len(guard['argv'])==9 and guard['argv'][-1]is None and guard['cwd']==ROOT,'closed guard command template')
        for record in (command,guard,docs['terminal_contract']):need(record['proof_acceptance']is record['full_port_complete']is False,'templates remain inert')
    return paths,refs


def definitions(source):return {node.name:ast.get_source_segment(source,node)for node in ast.parse(source).body if isinstance(node,(ast.FunctionDef,ast.ClassDef))}


def once(source,before,after):
    need(source.count(before)==1,'one exact source replacement '+before[:80]);return source.replace(before,after)


def globals_only(source,values):
    raw=source.encode();offsets=[0]
    for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
    edits=[]
    for name,value in values.items():
        nodes=[n for n in ast.parse(source).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
        need(len(nodes)==1,'one exact module binding '+name);node=nodes[0].value
        edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,value.encode()))
    for start,end,value in sorted(edits,reverse=True):raw=raw[:start]+value+raw[end:]
    return raw.decode()


def literal_changes(source,mapping):
    raw=source.encode();offsets=[0]
    for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
    edits=[];hits={key:0 for key in mapping}
    for node in ast.walk(ast.parse(source)):
        if isinstance(node,ast.Constant)and type(node.value)in(str,int)and node.value in mapping:
            hits[node.value]+=1;edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,repr(mapping[node.value]).encode()))
    need(all(hits.values()),'every closed literal binding present')
    for start,end,value in sorted(edits,reverse=True):raw=raw[:start]+value+raw[end:]
    return raw.decode(),hits


def fragment_text(fragment):
    need(type(fragment)is bytes and digest(fragment)==FRAGMENT_SHA,'exact summary fragment bytes')
    text=fragment.decode();defs=definitions(text)
    need(set(defs)==FRAGMENT_NAMES,'closed five-function metadata fragment')
    need(all(isinstance(n,(ast.Expr,ast.FunctionDef))for n in ast.parse(text).body),'fragment has no operational top-level behavior')
    return '\n\n'.join(defs[name]for name in ('summary_need','load_metadata_summary','authenticated_inventory_sizes','validate_initial_preparation_summary','validate_writer_summary_metadata'))+'\n'


def build_consumer(role,baseline,fragment,parameters_value,metadata,*,current_base_fragment=None):
    need(type(baseline)is bytes and digest(baseline)==BASELINES.get(role,(None,None))[1],'exact frozen consumer baseline')
    paths,refs=parameters(role,parameters_value,metadata);old=baseline.decode();new=old
    shared=fragment_text(fragment)
    need(not(FRAGMENT_NAMES&set(definitions(old))),'new helper names absent')
    constants='HISTORICAL_SUMMARY_SOURCE='+repr(SUMMARY_SOURCE)+'\nHISTORICAL_SUMMARY_POLICY='+repr(SUMMARY_POLICY)+'\n'
    strengthened=[];literal_hits={};changed_globals={};changes=[]
    if role=='preparation':
        changed_globals={name:'pathlib.Path('+repr(paths[key])+')'for name,key in [('O','root_launch'),('A','attempt'),('H','capture_source_directory'),('D','destination')]}
        new=globals_only(new,changed_globals)
        relative=lambda value,base:str(PurePosixPath(value).relative_to(base))
        mapping={
          'persistent-string-promotion-boundary-preparation-root-disposition-v9.json':relative(paths['request'],C),
          '4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2':refs['command_template']['sha256'],
          'bdf3b0b4c31528b81caee24ddb940a3018f6fdd4f0779351bd82571122a45bf0':refs['terminal_contract']['sha256'],
          'persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json':relative(paths['binding'],E),
          'd875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448':refs['binding']['sha256'],
          'persistent-string-promotion-boundary-selection-v9-draft/history-selection.json':relative(paths['selected_history'],E),
          'd69aaa3ab42f600473dfd6dfee74bf1e6fa7a44ece6f68ee3a1a5b11c7d8cff4':refs['selected_history']['sha256'],
          'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json':relative(paths['acceptance_contract'],E),
          'c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231':refs['acceptance_contract']['sha256'],
          'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json':relative(paths['acceptance_output'],C),
          'persistent_string_promotion_v8_boundary_preparation_v1':'persistent_string_promotion_v13_boundary_preparation_v1',
          13200:parameters_value['input_count'],1930776005:parameters_value['input_bytes'],13201:parameters_value['input_count']+1,585:704,59:68,
        }
        new,literal_hits=literal_changes(new,mapping)
        need(literal_hits=={key:(4 if key in(13200,1930776005)else 2 if key=='persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'else 1)for key in mapping},'exact closed preparation literal census')
        new=once(new,repr(OLD_SESSIONS),repr(SESSIONS))
        new=once(new,'post_disposition_sessions archive_representation physical_identity_or_current_absence_observed','post_disposition_sessions archive_representation historical_representation physical_identity_or_current_absence_observed')
        before="inventory=obj(A/'input-inventory.json');assert set(inventory)==set(pins)"
        after="inventory_ref=outcome['files']['inventory'];assert inventory_ref['path']==str(A/'input-inventory.json')\ninventory=obj(A/'input-inventory.json',inventory_ref['sha256']);assert set(inventory)==set(pins)"
        new=once(new,before,after);strengthened.append('inventory parse bound to exact outcome path/SHA')
        before="prepared=obj(D/'preparation-result.json');history=obj(D/'post-disposition-history.json')"
        after="prepared_ref=outcome['files']['preparation_result'];history_ref=outcome['files']['history']\nassert prepared_ref['path']==str(D/'preparation-result.json')and history_ref['path']==str(D/'post-disposition-history.json')\nprepared_raw=read(D/'preparation-result.json',prepared_ref['sha256']);history_raw=read(D/'post-disposition-history.json',history_ref['sha256'])\nprepared=json.loads(prepared_raw);history=json.loads(history_raw)"
        new=once(new,before,after);strengthened.extend(['preparation-result parse bound to exact outcome path/SHA','history parse bound to exact outcome path/SHA; retain same bytes for size'])
        anchor="assert canonical(prepared['required_absent_pids'])==canonical(selected_history['control_pids'])"
        new=once(new,anchor,anchor+"\nvalidate_initial_preparation_summary(prepared,pins,inventory,history_raw,lambda value:read(pathlib.Path(value['path']),value['sha256']))")
        new=once(new,"collection=obj(O/'tool-terminal-collection.json');outcome=obj(A/'outcome.json')",constants+'\n'+shared+"\ncollection=obj(O/'tool-terminal-collection.json');outcome=obj(A/'outcome.json')")
        changes=['exact V13 preparation fields/schema and frozen13-job literals','explicit source/path/N/P parameter bindings','three direct descriptor-bound metadata parses','prepare-only fixed summary validation from N+history census']
        for name,text in definitions(old).items():need(definitions(new)[name]==text,'all original preparation helper bytes unchanged '+name)
    else:
        need(type(current_base_fragment)is bytes and digest(current_base_fragment)==CURRENT_BASE_SHA,'exact current-base successor fragment supplied')
        current_defs=definitions(current_base_fragment.decode());need(set(current_defs)=={'current_base'},'one current-base fragment')
        changed_globals={
          'H':'Path('+repr(str(PurePosixPath(refs['writer']['path']).parent))+')',
          'SELF':'Path('+repr(paths['self'])+')','OUT':'Path('+repr(paths['output'])+')','ACCEPTANCE':'Path('+repr(paths['acceptance'])+')','COLLECTION':'Path('+repr(paths['collection'])+')',
          **{name:'(Path('+repr(refs[key]['path'])+'),'+repr(refs[key]['sha256'])+')'for name,key in [('WRITER','writer'),('WRITER_REVIEW','writer_root_review'),('COMMAND','command_template'),('GUARD_COMMAND','guard_command_template'),('TERMINAL','terminal_contract')]},
        }
        new=globals_only(new,changed_globals)
        new=once(new,definitions(new)['current_base'],constants+'\n'+shared+'\n'+current_defs['current_base'])
        anchor="    materialized=docs['materialization_result'];expected_boundary="
        replacement="    materialized=docs['materialization_result']\n    validated_historical_summary=validate_writer_summary_metadata(original,binding,materialized,pins,docs['inventory'],read.raw)\n    expected_boundary="
        new=once(new,anchor,replacement)
        before="'root_assertion_scope':'Explicit complete finite serial history and one-shot root slot; no proof or reusable-origin acceptance.',**FALSE}"
        after="'root_assertion_scope':'Explicit complete finite serial history and one-shot root slot; no proof or reusable-origin acceptance.','historical_representation':validated_historical_summary,**FALSE}"
        new=once(new,before,after)
        changes=['explicit reviewed writer/template/path descriptor bindings','exact V13 migration and one V8 current-recipe schema specialization','validate original prepare-only summary with M0 inventory subset','validate nested prepare+validate summary with full writer inventory before exact expected_boundary inclusion']
        for name,text in definitions(old).items():
            if name not in ('verify','current_base'):need(definitions(new)[name]==text,'all other writer-post definition bytes unchanged '+name)
    ast.parse(new)
    added=set(definitions(new))-set(definitions(old));need(added==FRAGMENT_NAMES,'only closed metadata helper definitions added')
    need(all(definitions(new)[name]==definitions(shared)[name]for name in FRAGMENT_NAMES),'exact shared fragment bytes embedded')
    need('actual_full_preparation_accepted' in new if role=='preparation'else 'actual_gate_materialization_accepted'in new,'existing acceptance vocabulary preserved, never invoked here')
    report={'schema':'promotion_v13_held_core_metadata_consumer_conservation_v1','role':role,'baseline':{'path':BASELINES[role][0],'sha256':BASELINES[role][1]},'candidate_sha256':digest(new.encode()),'changed_module_bindings':sorted(changed_globals),'exact_literal_hit_counts':{str(key):value for key,value in literal_hits.items()},'added_definitions':sorted(added),'changed_existing_definitions':[]if role=='preparation'else['current_base','verify'],'preserved_existing_definitions':sorted(name for name in definitions(old)if role=='preparation'or name not in('current_base','verify')),'strengthened_metadata_reads':strengthened,'authorized_delta':changes,'summary_source':SUMMARY_SOURCE,'summary_policy':SUMMARY_POLICY,'required_review_controls':[SUMMARY_ROOT,SUMMARY_PEER],'raw_journal_terminal_chronology_budgets_unchanged':True,'nonpreparation_protocol_schemas_unchanged':True,'current_recipe_schema_specialization':'V5 to V8; replaces old V7 specialization','operational_source_placement_performed':False,'actual_acceptance_created':False,'provider_or_payload_operation_performed':False,**FALSE}
    return new.encode(),report
