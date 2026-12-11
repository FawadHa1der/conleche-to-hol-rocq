"""Clearly fictional source-generation inputs only; no candidate paths are opened."""
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).absolute().parent
E=HERE.parent
C=E.parent


def load_builder():
    source=(HERE/'build.py').read_bytes()
    namespace={'__name__':'fictional_held_builder_fixture','__file__':str(HERE/'build.py')}
    exec(compile(source,str(HERE/'build.py'),'exec'),namespace)
    return namespace


def encode(value):return (json.dumps(value,sort_keys=True,indent=2)+'\n').encode()


def make_fixture(role):
    builder=load_builder();root=str(E/'fictional-core-metadata-review')
    metadata={}
    def add(path,value):
        raw=value if type(value)is bytes else encode(value)
        metadata[path]=raw;return {'path':path,'sha256':hashlib.sha256(raw).hexdigest()}
    flags={'proof_acceptance':False,'full_port_complete':False}
    if role=='preparation':
        paths={'root_launch':root+'/capture-root-launch','attempt':root+'/capture-attempt','capture_source_directory':root+'/capture-source','destination':root+'/bindings','request':root+'/capture-request.json','binding':root+'/selection/binding.json','selected_history':root+'/selection/history.json','acceptance_contract':root+'/acceptance-contract.json','acceptance_output':root+'/preparation-acceptance.json'}
        capture=add(paths['capture_source_directory']+'/prepare.py',b'FICTIONAL_CAPTURE_SOURCE_ONLY = True\n')
        command=add(paths['capture_source_directory']+'/command-template.json',{'schema':'persistent_string_promotion_boundary_preparation_command_template_v1','argv':['fictional-python','-I','-B','-c','FICTIONAL_INERT_LOADER',capture['path'],capture['sha256'],capture['sha256'],None],**flags})
        terminal=add(paths['capture_source_directory']+'/terminal-collection-contract.json',{'collection_path':paths['root_launch']+'/tool-terminal-collection.json','poll_fields':['tool','arguments','tool_result','recorded_utc'],**flags})
        pins={builder['SUMMARY_SOURCE']['path']:builder['SUMMARY_SOURCE']['sha256'],builder['SUMMARY_POLICY']['path']:builder['SUMMARY_POLICY']['sha256'],root+'/fictional-leaf':'a'*64}
        jobs=[{'session_id':value,'fictional':True}for value in [None,*builder['SESSIONS']]]
        controls=list(range(20000,20068))
        binding=add(paths['binding'],{'schema':'persistent_string_promotion_v8_boundary_bindings_v1','input_refs':pins,'post_disposition_jobs':jobs,'all_known_control_pids':controls,**flags})
        selected=add(paths['selected_history'],{'binding':binding,'jobs':jobs,'post_disposition_sessions':builder['SESSIONS'],'leaders':[{'fictional_id':i}for i in range(704)],'control_pids':controls,**flags})
        contract=add(paths['acceptance_contract'],{'future_record_schema':'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','exact_fields':['fictional_field_'+str(i)for i in range(24)],'future_record_path':paths['acceptance_output'],'history_path':paths['destination']+'/post-disposition-history.json','preparation_result_path':paths['destination']+'/preparation-result.json','tool_terminal_collection_path':paths['root_launch']+'/tool-terminal-collection.json',**flags})
        descriptors={'capture_source':capture,'command_template':command,'terminal_contract':terminal,'binding':binding,'selected_history':selected,'acceptance_contract':contract}
        count,total=3,5000000
    else:
        paths={'self':root+'/writer-root-launch/review-writer.py','output':root+'/writer-post','acceptance':root+'/writer-acceptance.json','collection':root+'/writer-root-launch/tool-terminal-collection.json'}
        writer=add(root+'/writer-source/materialize.py',b'FICTIONAL_WRITER_SOURCE_ONLY = True\n')
        review=add(root+'/writer-root-review.json',{'source_review_passed':True,'blocking_findings':[],'checked_files':{writer['path']:writer['sha256']},**flags})
        command=add(root+'/writer-source/command-template.json',{'argv':['fictional-python','-I','-B','-c','FICTIONAL_INERT_LOADER',writer['path'],writer['sha256'],writer['sha256'],None],**flags})
        guard=add(root+'/writer-source/guard-command-template.json',{'argv':['fictional-python','-I','-B','-c','FICTIONAL_INERT_LOADER','fictional-guard','a'*64,'a'*64,None],'cwd':builder['ROOT'],**flags})
        terminal=add(root+'/writer-source/terminal-collection-contract.json',{'fictional':True,**flags})
        descriptors={'writer':writer,'writer_root_review':review,'command_template':command,'guard_command_template':guard,'terminal_contract':terminal}
        count=total=None
    parameters={'schema':'promotion_v13_core_metadata_consumer_parameters_v1','paths':paths,'descriptors':descriptors,'input_count':count,'input_bytes':total,**builder['FALSE']}
    return parameters,metadata


def derive(role):
    builder=load_builder();parameters,metadata=make_fixture(role)
    baseline=Path(builder['BASELINES'][role][0]).read_bytes()
    fragment=(HERE/'metadata_summary.py').read_bytes()
    current=(E/'persistent-string-promotion-v13-post-current-base-fragment-v1/current_base.py').read_bytes()
    result,report=builder['build_consumer'](role,baseline,fragment,parameters,metadata,current_base_fragment=current)
    return result,report,parameters,metadata
