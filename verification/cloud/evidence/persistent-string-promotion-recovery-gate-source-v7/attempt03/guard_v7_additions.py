# Additive fragment: no V6 global, class or function is rebound.
import datetime as V7_datetime

V7_PLAN=CLOUD/'persistent-string-promotion-launcher-candidate-v7.json'
V7_PLAN_SHA = '11a80f1b0f7198aec5fdb2b893da830e31b4c5dae36d89b74ac944d5d77f2683'
V7_OUTER=CLOUD/'evidence/launch-persistent-string-promotion-actual-v7.py'
V7_OUTER_SHA = '383ad0bbb247e70ed3836fbec30c394ca3bbe799c7ecfce8c923ae2a6282a1ef'
V7_REVIEW=CLOUD/'persistent-string-promotion-recovery-root-source-review-v7.json'
V7_MODULES={
 'recovery':{'path':str(CLOUD/'evidence/persistent-string-promotion-recovery-gate-source-v7/recovery_operational_v7.py'),'sha256':'bafae6c6456f6100b9d35bac880a16b54c6de62c1bb0e2f19c5c068d2e65f5ea'},
 'post':{'path':str(CLOUD/'evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'),'sha256':'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'},
 'peer':{'path':str(CLOUD/'evidence/hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py'),'sha256':'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'},
 'capture':{'path':str(CLOUD/'evidence/hol-remaining100-completed-audit-post-capture-source-v2/capture.py'),'sha256':'9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'},
}


class V7BoundInputs(BoundInputs):
    """Same canonical seven-identity contract, with explicit finite byte caps."""
    def __init__(self):
        super().__init__();self.v7_sizes={}
    def bind(self,path,digest,retain=True,gate=False):
        require(type(digest)is str and re.fullmatch('[0-9a-f]{64}',digest)is not None,'complete input SHA256 required')
        path,before=canonical(path,gate)
        require(0<=before.st_size<=256*1024**2,'V7 per-leaf byte cap')
        proposed=dict(self.v7_sizes);proposed[str(path)]=before.st_size
        require(len(proposed)<=16384 and sum(proposed.values())<=2*1024**3,'V7 finite input count/total byte cap')
        hashed=hashlib.sha256();chunks=[];count=0
        with path.open('rb')as stream:
            require(identity(os.fstat(stream.fileno()))==identity(before),'input descriptor changed before read')
            while True:
                chunk=stream.read(1024*1024)
                if not chunk:break
                count+=len(chunk);require(count<=before.st_size,'input grew beyond bounded original size')
                hashed.update(chunk)
                if retain:chunks.append(chunk)
            require(identity(os.fstat(stream.fileno()))==identity(before),'input descriptor changed during read')
        require(count==before.st_size and identity(path.lstat())==identity(before)and path.resolve(strict=True)==path,'input path/size changed during read')
        require(hashed.hexdigest()==digest,'input SHA256 changed: '+str(path))
        row=(digest,identity(before))
        require(str(path)not in self.inputs or self.inputs[str(path)]==row,'conflicting or changed input binding')
        self.inputs[str(path)]=row;self.v7_sizes=proposed
        return b''.join(chunks)if retain else None


def v7_source_authority(bound,gate,plan):
    require(type(gate)is dict and gate.get('schema')=='persistent_string_promotion_root_recovery_one_shot_schedule_v7','dedicated V7 recovery gate')
    require(gate['issuer']=='root' and gate['one_shot']is True and gate['serial_slot_assigned']is True and
            gate['all_intervening_jobs_listed']is True and gate['all_command_receipts_listed']is True and
            gate['proof_acceptance']is False and gate['full_port_complete']is False,'root one-shot complete recovery gate')
    require(same_json(gate['plan'],{'path':str(V7_PLAN),'sha256':V7_PLAN_SHA})and
            same_json(gate['base_plan'],{'path':str(PLAN),'sha256':PLAN_SHA})and
            same_json(gate['launcher'],{'path':str(V7_OUTER),'sha256':V7_OUTER_SHA}),'V7 selects different frozen source')
    require(type(gate['guard'])is dict and set(gate['guard'])=={'path','sha256'}and
            gate['guard']['path']==str(Path(__file__).absolute()),'root gate selects different V7 guard')
    bound.bind(gate['guard']['path'],gate['guard']['sha256'],retain=False)
    require(type(gate['source_root_review'])is dict and gate['source_root_review'].get('path')==str(V7_REVIEW),'fixed V7 root source review path')
    review=bound.descriptor(gate['source_root_review'])
    fields={'schema','issuer','recorded_utc','source_review_passed','blocking_findings','checked_files',
            'independent_source_review','execution_authorization','proof_acceptance','full_port_complete'}
    require(type(review)is dict and set(review)==fields and
            review['schema']=='persistent_string_promotion_recovery_root_source_review_v7' and review['issuer']=='root'and
            review['source_review_passed']is True and same_json(review['blocking_findings'],[]),'closed V7 root source clearance')
    for key in ('execution_authorization','proof_acceptance','full_port_complete'):
        require(review[key]is False,'source review cannot grant actual execution or acceptance')
    require(same_json(review['independent_source_review'],gate['source_peer_review']),'V7 independent source review binding')
    peer=bound.descriptor(gate['source_peer_review'])
    require(type(peer)is dict and peer['proof_acceptance']is False and peer['full_port_complete']is False,'source peer scope')
    require(type(review['checked_files'])is dict and bool(review['checked_files']),'V7 complete checked source map')
    required={**plan['source_inputs'],str(V7_PLAN):V7_PLAN_SHA,str(V7_OUTER):V7_OUTER_SHA,
              gate['guard']['path']:gate['guard']['sha256'],gate['source_peer_review']['path']:gate['source_peer_review']['sha256'],
              **{str(CLOUD/(name+'.py')):digest for name,digest in HELPERS.items()}}
    require(all(review['checked_files'].get(path)==digest for path,digest in required.items()),'V7 source clearance omits required source')
    bound.map(review['checked_files'])
    issued=V7_datetime.datetime.fromisoformat(gate['issued_utc'])
    cleared=V7_datetime.datetime.fromisoformat(review['recorded_utc'])
    now=V7_datetime.datetime.now(V7_datetime.timezone.utc)
    require(issued.utcoffset()==cleared.utcoffset()==V7_datetime.timedelta(0)and cleared<=issued<=now and
            (now-issued).total_seconds()<=120,'V7 source/one-shot chronology or freshness')


def v7_bind_base_source_closure(bound):
    """Retain V6 preimport recipe/source closure without invoking its ordinary lane."""
    plan=bound.json(PLAN,PLAN_SHA)
    review=bound.json(REVIEW,REVIEW_SHA);bound.bind(PEER,PEER_SHA,retain=False)
    activation=bound.json(ACTIVATION,ACTIVATION_SHA)
    require(review['source_review_passed']is True and same_json(review['blocking_findings'],[])and review['execution_authorization']is False,'V6 source-only outer root clearance')
    require(same_json(review['activation_conditions'],{'path':str(ACTIVATION),'sha256':ACTIVATION_SHA})and
            activation['actual42729_zero_command_branch_forbidden']is True and
            activation['exact_collected_terminal_and_all_later_jobs_required']is True,'unchanged ordinary activation scope')
    bound.map(plan['source_pins']);bound.map(review['checked_files'])
    recipe=bound.descriptor(plan['recipe']);bound.descriptor(plan['independent_recipe_review'])
    recipe_review=bound.descriptor(plan['root_recipe_review']);concrete=bound.descriptor(plan['concrete_recipe'])
    require(type(recipe_review['checked_inputs'])is int and recipe_review['checked_inputs']==986 and
            len(recipe_review['checked_files'])==986,'exact reviewed V4 recipe map')
    bound.map(recipe_review['checked_files'])
    for record in (recipe,recipe_review,concrete):require(record['execution_authorization']is False,'source recipe cannot authorize execution')
    bound.bind(recipe['command_argv'][1],plan['driver_sha256'],retain=False)
    bound.bind(recipe['outer_request_expected']['plan'],recipe['plan_sha256'],retain=False)
    bound.bind(recipe['outer_request_expected']['source_pins'],recipe['source_pins_sha256'],retain=False)
    bound.bind(concrete['expected_request']['path'],plan['expected_request_sha256'],retain=False)


def main_v7():
    runtime_guard()
    require(len(sys.argv)==3,'exact canonical root gate path and SHA arguments required')
    gate_path,gate_sha=sys.argv[1:]
    probe=V7BoundInputs();probe.bind(PYTHON,PYTHON_SHA,retain=False)
    gate=probe.json(gate_path,gate_sha,gate=True)
    require(type(gate)is dict,'gate must be a JSON object')
    if gate.get('schema')=='persistent_string_promotion_root_one_shot_schedule_v2':
        # Literal delegation: unchanged globals/main load the existing V6
        # outer, source review, plan and mandatory ordinary42729 terminal.
        return main()
    require(gate.get('schema')=='persistent_string_promotion_root_recovery_one_shot_schedule_v7','unknown gate route')
    plan=probe.json(V7_PLAN,V7_PLAN_SHA)
    require(plan['schema']=='persistent_string_promotion_recovery_source_plan_v7'and same_json(plan['modules'],V7_MODULES),'V7 exact module source plan')
    v7_source_authority(probe,gate,plan)
    outer=probe.bind(V7_OUTER,V7_OUTER_SHA)
    helpers={name:probe.bind(CLOUD/(name+'.py'),digest)for name,digest in HELPERS.items()}
    buffers={name:probe.bind(value['path'],value['sha256'])for name,value in V7_MODULES.items()}
    probe.map(plan['source_inputs']);v7_bind_base_source_closure(probe);probe.finish()
    for name,content in helpers.items():
        require(name not in sys.modules,'helper module appeared before dispatch')
        module=types.ModuleType(name);module.__file__=str(CLOUD/(name+'.py'));sys.modules[name]=module
        exec(compile(content,module.__file__,'exec',dont_inherit=True,optimize=0),module.__dict__)
    namespaces={}
    for name,content in buffers.items():
        scope={'__name__':'_v7_checked_'+name,'__file__':V7_MODULES[name]['path']}
        exec(compile(content,scope['__file__'],'exec',dont_inherit=True,optimize=0),scope)
        namespaces[name]=scope
    frame={'gate_path':gate_path,'gate_sha256':gate_sha,'modules':namespaces,'bound':probe,
           'source_refs':{'guard':gate['guard'],'outer':gate['launcher']}}
    sys.argv=[str(V7_OUTER),'--root-scheduling-gate',gate_path,'--root-scheduling-gate-sha256',gate_sha]
    exec(compile(outer,str(V7_OUTER),'exec',dont_inherit=True,optimize=0),
         {'__name__':'__main__','__file__':str(V7_OUTER),'_V7_CHECKED_FRAME':frame})
