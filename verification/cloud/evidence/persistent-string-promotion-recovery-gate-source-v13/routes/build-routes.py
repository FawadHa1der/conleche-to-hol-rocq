#!/usr/bin/env python3
"""Source-only renderer. Never imports or runs the rendered helper."""
import ast, hashlib, json, pathlib, pprint, sys
ROOT=pathlib.Path('/workspace/conleche-to-hol-rocq')
C=ROOT/'verification/cloud'; E=C/'evidence'; H=E/'persistent-string-promotion-recovery-gate-source-v13/routes'
BASE=E/'persistent-string-promotion-recovery-gate-source-v12/recovery_operational_v12.py'
BASE_SHA='552cabb66ce15b6aae177f29bbdc076f5f1829b63d66a2de5614320be85c9fd8'
def read(path):
    p=pathlib.Path(path)
    assert p.is_relative_to(C) and p.stat().st_size<=16*2**20
    return p.read_bytes()
def descriptor(path):
    return {'path':str(path),'sha256':hashlib.sha256(read(path)).hexdigest()}
def load(path):return json.loads(read(path))
def once(s,a,b):
    assert s.count(a)==1,(a,s.count(a))
    return s.replace(a,b)
def render(parameters):
    raw=read(BASE); assert hashlib.sha256(raw).hexdigest()==BASE_SHA
    source=raw.decode(); tree=ast.parse(source)
    defs={n.name:ast.get_source_segment(source,n)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    O=E/'persistent-string-promotion-generation7-preservation-actual-v1'
    S=E/'persistent-string-promotion-generation7-preservation-source-v1'
    R=E/'persistent-string-promotion-generation7-preservation-root-source-v1'
    root_actual=load(C/'persistent-string-promotion-generation7-preservation-root-actual-review-v1.json')
    recipe=load(S/'launch-recipe.json'); outcome=load(O/'outer-outcome.json')
    receipt=load(O/'retained-attempt/receipt.json')
    anchors={key:descriptor(path)for key,path in {
        'collection':O/'tool-terminal-collection.json','launch_start':O/'launch-start.json',
        'launcher':R/'launch.py','loader':S/'exact-source-dispatch-guard.py.txt',
        'manifest':E/'persistent-string-promotion-failure-v7/archive-manifest.json',
        'outcome':O/'outer-outcome.json','preflight':O/'preflight.json','recipe':S/'launch-recipe.json',
        'root_actual':C/'persistent-string-promotion-generation7-preservation-root-actual-review-v1.json',
        'root_confirmation_source':O/'confirm-v2.py',
        'root_source':C/'persistent-string-promotion-generation7-preservation-root-source-review-v1.json',
        'source_peer':C/'persistent-string-promotion-generation7-preservation-independent-source-review-v1.json',
        'template':R/'command-template.json','worker':S/'worker.py'}.items()}
    anchors['archive']={key:root_actual['archive'][key]for key in ('path','sha256')}
    anchors['receipt']={'path':outcome['attempt']+'/receipt.json','sha256':outcome['receipt_sha256']}
    failed_history=load(E/'persistent-string-promotion-generation7-preservation-metadata-v1/history.json')
    failed_job=failed_history['jobs'][-1]
    constants={
        'V13_HELPER_STATUS':'SOURCE_CANDIDATE' if all(parameters.values()) else 'HELD_PENDING_SOURCE',
        'V13_PREPARATION_CHECKED_SOURCE':str(ROOT/'rocq/AguaLArenaNameStringPromotionPreparation.v'),
        'V13_PREPARATION_CHECKED_BEFORE':str(E/'name-string-preparation-v7-syntax-candidate-v1/before.v'),
        'V13_PREPARATION_CHECKED_OLD':'a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e',
        'V13_PREFIX_HISTORY':parameters['prefix_history'],'V13_PREFIX_VECTORS':parameters['prefix_vectors'],
        'V13_PREFIX_STATUS':parameters['prefix_status'],
        'V13_FAILURE_METADATA':failed_history['root_failure_metadata'],
        'V13_FAILED_RECEIPT':failed_history['failed_receipt'],
        'V13_FAILED_JOB_ANCHORS':{key:failed_job[key]for key in ('collection','launch_start','outcome')},
        'V13_FAILED_CONTROL_HISTORY':descriptor(E/'persistent-string-promotion-generation7-preservation-metadata-v1/history.json'),
        'V13_FAILED_RECEIPT_METADATA':failed_history['failure_receipt_metadata'],
        'V13_G7_COLLECTION_SCHEMA':'promotion_generation7_preservation_actual_tool_terminal_collection_v1',
        'V13_G7_OUTCOME_SCHEMA':'promotion_generation7_preservation_outer_outcome_v1',
        'V13_G7_SOURCE':str(S),'V13_G7_OUTER':str(O),
        'V13_G7_EVIDENCE_ROOT':recipe['job_evidence_root'],'V13_G7_ATTEMPT':outcome['attempt'],
        'V13_G7_ANCHORS':anchors,'V13_G7_RAW_EVIDENCE':receipt['evidence_files'],
        'V13_HISTORY_STATIC_BINDINGS':{
            'canonical_promotion':parameters['canonical_promotion'],
            'v7_root_preservation_disposition':parameters['v7_root_preservation_disposition'],
            'v7_independent_preservation_review':parameters['v7_independent_preservation_review'],
            'v7_manifest':anchors['manifest'],'v7_collection':anchors['collection'],
            'v7_root_actual':anchors['root_actual'],'v7_root_source':anchors['root_source'],'v7_source_peer':anchors['source_peer'],
            **{key:parameters[key]for key in ('prefix_history','prefix_vectors','prefix_status')}}}
    clones=[]
    for name in ('job','template_argv','controls','preservation_receipt','collected_pair','collection_validator'):
        text=defs['v12_generation6_'+name]
        for a,b in [('v12_generation6','v13_generation7'),('V12_G6','V13_G7'),('generation6','generation7'),('generation 6','generation 7'),('failure-v6','failure-v7'),('v12_history_require_activation','v13_history_require_activation')]:text=text.replace(a,b)
        if name=='job':text=text.replace('exact64642','exact87576')
        if name=='controls':
            for a,b in [('138476','170834'),('138478','170836'),('138479','170837'),('138480','170838'),('138483','170841'),('5099763','6284648'),('5099762','6284647'),('5099760','6284645'),('5099898','6284786')]:text=text.replace(a,b)
        if name=='preservation_receipt':
            text=text.replace("legacy['v12_pool_provenance']","legacy['v13_preparation_provenance']").replace('failed V6','failed V7')
            for a,b in [('3150','3215'),('3114','3156'),('3153','3218')]:text=text.replace(a,b)
            text+='\n    need(same(receipt[\'evidence_files\'],V13_G7_RAW_EVIDENCE),\'generation7 closed five raw evidence declarations\')\n    root=inputs.doc(V13_G7_ANCHORS[\'root_actual\'])\n    for name,sha in V13_G7_RAW_EVIDENCE.items():\n        path=V13_G7_ATTEMPT+\'/\'+name\n        need(root[\'checked_files\'].get(path)==sha,\'generation7 root checked map omitted raw evidence\')\n        inputs.raw({\'path\':path,\'sha256\':sha})'
        if name=='collected_pair':
            for a,b in [('20696','87576'),("['b61bf2','656fe3','27611d']","['c4b467','8c90a4','9565ee']"),('27611d','9565ee'),('47944859','49276239'),('13343','13392'),('==121','==118'),('3153','3218')]:text=text.replace(a,b)
        if name=='collection_validator':
            text=once(text,"terminal_exit in (0, 1)","terminal_exit == 0")
            text=once(text,"replacements = {'schema': 0, 'exit': 0, 'stdout': 0}","command_expr = ast.dump(ast.parse(\"args['cmd'] == shlex.join(argv)\", mode='eval').body, include_attributes=False)\n    replacements = {'schema': 0, 'exit': 0, 'stdout': 0, 'command': 0}")
            text=once(text,"            return self.generic_visit(node)\n\n        def visit_Call", "            if shape == command_expr:\n                replacements['command'] += 1\n                return ast.copy_location(ast.parse(\"args['cmd'] == exact_all_token_quote(argv) and shlex.split(args['cmd']) == argv\", mode='eval').body, node)\n            return self.generic_visit(node)\n\n        def visit_Call")
            text=once(text,"{'schema': 1, 'exit': 1, 'stdout': 1}","{'schema': 1, 'exit': 1, 'stdout': 1, 'command': 1}")
            text=once(text,"'sorted_default_json': lambda value: json.dumps(value, sort_keys=True)","'sorted_default_json': lambda value: json.dumps(value, sort_keys=True),\n                 'exact_all_token_quote': v13_exact_all_token_quote")
            text=text.replace('Only three AST predicates','Only four AST predicates').replace('exact three bounded','exact four bounded').replace('three-field-specialization','four-field-specialization').replace('encoder are specialized','encoder and exact all-token quoting are specialized')
        clones.append(text)
    changes={}
    text=defs['v10_historical_checked_map']
    text=once(text,"        else:\n            inputs.raw({'path': path, 'sha256': sha})", "        elif path == V13_PREPARATION_CHECKED_SOURCE and sha == V13_PREPARATION_CHECKED_OLD:\n            provenance = legacy['v13_preparation_provenance'](inputs, history)\n            retained = ref(provenance['before_source'])\n            need(same(retained, {'path': V13_PREPARATION_CHECKED_BEFORE, 'sha256': V13_PREPARATION_CHECKED_OLD}),\n                 'exact retained historical a7de Preparation source only')\n            inputs.raw(retained)\n        else:\n            inputs.raw({'path': path, 'sha256': sha})")
    changes['v10_historical_checked_map']=text
    text=defs['later_history'].replace('v12_history_require_activation()','v13_history_require_activation()').replace('post_disposition_history_v12','post_disposition_history_v13').replace('v12_history_scope(inputs,history,context)','v13_history_scope(inputs,history,context)').replace('rc=v12_receipt_exit(','rc=v13_receipt_exit(').replace('inputs.doc(V12_PREFIX_VECTORS)','inputs.doc(V13_PREFIX_VECTORS)').replace('exact585/59','exact704/68')
    text=once(text,"        if v12_generation6_job(job):","        if v13_generation7_job(job):\n            collection,outcome=v13_generation7_collected_pair(inputs,job,legacy,history)\n        elif v12_generation6_job(job):")
    text=once(text,'        pids.update(control)',"        if type(job['session_id'])is int and job['session_id']==48634:\n            need(same(sorted(control),v13_failed_job_controls(inputs,job,legacy)),'complete exact failed V7 control and raw evidence union')\n        pids.update(control)")
    changes['later_history']=text
    changes['validate']=once(defs['validate'],'v12_history_require_activation()','v13_history_require_activation()')
    for name,text in changes.items():source=once(source,defs[name],text)
    source+='\n\n# Additive closed V13 source/history routes; inherited runtime policies unchanged.\n'
    source+='\n'.join(key+' = '+pprint.pformat(value,width=110,sort_dicts=True)for key,value in constants.items())+'\n\n'
    source+=read(H/'new-history-functions.py.txt').decode()+'\n\n'
    source+='def v13_exact_all_token_quote(argv):\n    need(type(argv)is list and all(type(value)is str for value in argv),\'closed argv strings\')\n    return " ".join("\'" + value.replace("\'", "\'\\\"\'\\\"\'") + "\'" for value in argv)\n\n'
    source+='\n\n'.join(clones)+'\n'
    parsed=ast.parse(source)
    finaldefs={n.name:ast.get_source_segment(source,n)for n in parsed.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    assert {name for name in defs if defs[name]!=finaldefs[name]}==set(changes)
    assert hashlib.sha256(finaldefs['Inputs'].encode()).hexdigest()=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23'
    return source
if __name__=='__main__':
    assert len(sys.argv)==3
    params=load(sys.argv[1]); destination=pathlib.Path(sys.argv[2])
    assert destination.is_relative_to(H) and not destination.exists()
    result=render(params).encode()
    with destination.open('xb')as f:f.write(result)
    print(json.dumps({'source':str(destination),'sha256':hashlib.sha256(result).hexdigest(),'bytes':len(result),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
