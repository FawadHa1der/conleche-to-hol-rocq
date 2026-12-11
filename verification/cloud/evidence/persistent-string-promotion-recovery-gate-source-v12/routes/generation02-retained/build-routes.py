"""Render inert V12 helper source from the immutable V11 helper and finite metadata."""
import ast,hashlib,json,pprint
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v12/routes'
BASE=E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py'
BASE_SHA='df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1'
checked={};changes=[]
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*1024**2
 s=hashlib.sha256(b).hexdigest();assert h is None or s==h;checked[str(p)]=s;return b
def descriptor(p,h=None):
 b=read(p,h);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def doc(p,h=None):return json.loads(read(p,h))
def save(name,text):
 b=text.encode()
 with(H/name).open('xb')as f:f.write(b)
 return {'path':str(H/name),'sha256':hashlib.sha256(b).hexdigest()}
def replacement(s,a,b,count=None):
 n=s.count(a);assert n>0 and(count is None or n==count),(a,n,count);changes.append({'old':a,'new':b,'occurrences':n});return s.replace(a,b)
def main():
 source=read(BASE,BASE_SHA).decode();tree=ast.parse(source)
 functions={n.name:ast.get_source_segment(source,n)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 prefix=E/'persistent-string-promotion-generation6-completed-history-prefix-v3'
 history_ref=descriptor(prefix/'history.json','e7e6c9947258fc5e18eaa69b96161601c90100591c972bf0a95c39936bb50cb5')
 history=doc(history_ref['path']);jobs=history['jobs'];assert len(jobs)==11
 vectors=descriptor(prefix/'vectors.json','8f2fafc0d07114b59f3c99773dac89d65b02d150f5866e858cef312b9c1e2c69')
 status=descriptor(prefix/'partial-admission-status.json','7656bb7f8394dad95433841ca0e5222a9fb3e8396a1c0ddf45733ca4625856f7')
 g6s=E/'persistent-string-promotion-generation6-preservation-source-v1';g6r=E/'persistent-string-promotion-generation6-preservation-root-source-v1';g6o=E/'persistent-string-promotion-generation6-preservation-actual-v1'
 anchors={k:descriptor(p)for k,p in {
 'template':g6r/'command-template.json','launcher':g6r/'launch.py','root_source':C/'persistent-string-promotion-generation6-preservation-root-source-review-v1.json',
 'source_peer':C/'persistent-string-promotion-generation6-preservation-independent-source-review-v1.json','recipe':g6s/'launch-recipe.json','worker':g6s/'worker.py','loader':g6s/'exact-source-dispatch-guard.py.txt',
 'collection':g6o/'tool-terminal-collection.json','outcome':g6o/'outer-outcome.json','launch_start':g6o/'launch-start.json','preflight':g6o/'preflight.json',
 'manifest':E/'persistent-string-promotion-failure-v6/archive-manifest.json','root_actual':C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json',
 'root_confirmation_source':g6o/'confirm.py'}.items()}
 anchors['receipt']=jobs[8]['receipt_refs'][0]
 anchors['archive']={'path':str(E/'persistent-string-promotion-failure-v6/whole-failed-generation.tar.gz'),'sha256':'4ff6cd1dfdd2616712baccdf905d72029bbcadb97155f1ec2265d909668feb19'}
 failure=descriptor(C/'persistent-string-promotion-v6-failure-root-metadata-disposition-v1.json','d73d4192bf085996e2a7603ac35bc06857aff9b5b3d211620fc50724f60cab37')
 failure_doc=doc(failure['path']);failure_receipt=failure_doc['failure_receipt']
 control_history=descriptor(E/'persistent-string-promotion-generation6-preservation-metadata-v1/history.json','73f6559974fd324808a39b9f75dd4e75b4dfb28eb815b9b6eab8c33eed70831a')
 promotion=descriptor(C/'pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json','184ca4eda933c46441de52faee8fa8bf6e6d9a522ab1543ee1b47fa328188f79')
 prom=doc(promotion['path'])
 newbefore=prom['retained_before_source']
 const={'V12_HELPER_STATUS':'SOURCE_CANDIDATE','V12_PREFIX_HISTORY':history_ref,'V12_PREFIX_VECTORS':vectors,'V12_PREFIX_STATUS':status,
 'V12_POOL_CHECKED_SOURCE':str(R/'rocq/AguaLArenaPoolCopy0.v'),'V12_POOL_CHECKED_BEFORE':newbefore['path'],'V12_POOL_CHECKED_OLD':newbefore['sha256'],
 'V12_FAILURE_METADATA':failure,'V12_FAILED_RECEIPT':failure_receipt,'V12_FAILED_JOB_ANCHORS':{k:jobs[7][k]for k in ('collection','outcome','launch_start')},'V12_FAILED_CONTROL_HISTORY':control_history,
 'V12_G6_COLLECTION_SCHEMA':'promotion_generation6_preservation_actual_tool_terminal_collection_v1','V12_G6_OUTCOME_SCHEMA':'promotion_generation6_preservation_outer_outcome_v1',
 'V12_G6_SOURCE':str(g6s),'V12_G6_OUTER':str(g6o),'V12_G6_EVIDENCE_ROOT':'/workspace/.proof-native/persistent-string-promotion-generation6-preservation-jobs-v1',
 'V12_G6_ATTEMPT':str(Path(anchors['receipt']['path']).parent),'V12_G6_ANCHORS':anchors}
 const['V12_HISTORY_STATIC_BINDINGS']={'canonical_promotion':promotion,'v6_root_preservation_disposition':descriptor(C/'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json','03328d58931aa11aad7a1477426df833215faf304b636b71bf4098808de8fa1c'),
 'v6_independent_preservation_review':descriptor(C/'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json','d7c29b653d67285e6e2a54a31b660f00629198b5d4b063b44f265eb0fdeb85d2'),
 **{'v6_'+k:anchors[k]for k in ('manifest','collection','root_actual','root_source','source_peer')},'prefix_history':history_ref,'prefix_vectors':vectors,'prefix_status':status}
 direct_specs={}
 for sid,version,index,contextsha in [(42707,2,9,'cea166670fbcc809a7af8256994d68bc9b4c3bc7e0b77e9220be012b41fc73c5'),(46293,3,10,'0b13807b44ee73d67f3406fd4c7382918478a62e4627db2b499b02333b460232')]:
  ctx=doc(E/f'persistent-string-promotion-generation6-completed-history-prefix-v{version}/context.json',contextsha)
  keys=('ancestry','collection','copy_manifest','receipt','request','runner_source','source_root')
  spec={k:ctx['sources'][k]for k in keys};spec['job']=jobs[index]
  spec['proposal']=ctx['sources']['proposal'if sid==42707 else'previous_proposal']
  spec['controls']=jobs[index]['control_pids'];spec['attempt']=str(Path(spec['receipt']['path']).parent)
  if sid==42707:
   spec.update({k:ctx['sources'][k]for k in ('copy_root','copy_parameters')});spec.update(chunks=['04dfc4','b6dcc6','b778ad','1749b8','f00f71'],elapsed=300.1148986480039,chain=[140062,140059,140058,140057,140055,599],cwd='/workspace/.proof-native/pool-copy0-v6-timing-diagnostic-v1')
  else:
   spec['previous_copy_manifest']=ctx['sources']['previous_copy_manifest'];spec.update(chunks=['995fab','02cbfa'],elapsed=2.692760077996354,chain=[142476,142473,142472,142471,142469,599],cwd='/workspace/.proof-native/pool-copy0-v6-qed-factor-diagnostic-v1')
   spec['root_actual']=descriptor(C/'pool-copy0-v6-qed-factor-root-actual-review-v1.json','5054e57b7d5f890694327a2a89c922dbcf8df4189f5d3f6123c666e93a852b2c')
   spec['peer_actual']=descriptor(C/'pool-copy0-v6-qed-factor-independent-actual-review-v1.json','b4823568dc038677f0fb303ced9558955bcb86c1ce8b798e6684093f24d6a114')
  direct_specs[sid]=spec
 const['V12_DIRECT_SPECS']=direct_specs
 const['V12_PRIOR_SEVEN_HISTORY']=descriptor(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json','f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f')
 text='"""Exact V12 history routes; inert source candidate, never an execution request."""\n'
 text+='\n'.join(k+' = '+pprint.pformat(v,sort_dicts=True,width=130)for k,v in const.items())+'\n\n'
 failed=functions['v11_receipt_exit']
 for a,b in [('v11_receipt_exit','v12_failed_70628_exit'),('V11_','V12_'),('73700','70628'),('V5','V6'),('v5','v6'),('105627','132797'),('105205','132233'),('3927349','4915789')]:failed=replacement(failed,a,b)
 failed=replacement(failed,"flags(receipt)\n", "flags(receipt)\n    need(receipt['elapsed_seconds']==300.14434465199884,'exact unrounded observed70628 timeout')\n")
 text+=failed+'\n\n'+"def v12_receipt_exit(inputs,job,receipt_ref,receipt):\n    if type(job['session_id'])is int and job['session_id']==70628:\n        return v12_failed_70628_exit(inputs,job,receipt_ref,receipt)\n    return v11_receipt_exit(inputs,job,receipt_ref,receipt)\n\n"
 controls=functions['v11_failed_job_controls']
 for a,b in [('v11_failed_job_controls','v12_failed_job_controls'),('V11_','V12_'),('73700','70628'),('generation5','generation6'),('V5','V6'),('105111','132226'),('105113','132228'),('105114','132229'),('105115','132230'),('105205','132233')]:controls=replacement(controls,a,b)
 text+=controls+'\n\n'
 for name in ('v11_generation5_job','v11_generation5_template_argv','v11_generation5_controls','v11_generation5_preservation_receipt','v11_generation5_collected_pair'):
  s=functions[name]
  for a,b in [('v11_generation5','v12_generation6'),('V11_G5','V12_G6'),('generation5','generation6')]:
   if a in s:s=replacement(s,a,b)
  if name.endswith('template_argv'):
   s=replacement(s," and same(peer['root_launcher_command_template'],V12_G6_ANCHORS['template'])",'')
   s=replacement(s,"flags(peer,('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))","flags(peer,('execution_authorization','proof_acceptance','full_port_complete'))")
  if name.endswith('controls'):
   for a,b in [('109912','138476'),('109914','138478'),('109915','138479'),('109916','138480'),('109919','138483'),('4104705','5099898')]:s=replacement(s,a,b)
   s=replacement(s,"(138480,138479,138479,4104592,'R'),(138479,138479,138478,4104592,'S'),\n                (138478,138478,138476,4104592,'S'),(138476,138476,599,4104590,'S')","(138480,138479,138479,5099763,'R'),(138479,138479,138478,5099762,'S'),\n                (138478,138478,138476,5099762,'S'),(138476,138476,599,5099760,'S')")
  if name.endswith('preservation_receipt'):
   for a,b in [('failure-v5','failure-v6'),("legacy['v11_pool_provenance']","legacy['v12_pool_provenance']"),('failed V5','failed V6'),('==2547','==3150'),('==2482','==3114'),('==2550','==3153'),('complete2550','complete3153')]:s=replacement(s,a,b)
  if name.endswith('collected_pair'):
   s=replacement(s,'v11_history_require_activation()','v12_history_require_activation()')
   for a,b in [('64642','20696'),('4282c6','27611d'),('44407803','47944859'),('13289','13343'),('==120','==121'),('==2550','==3153')]:s=replacement(s,a,b)
   s=replacement(s,"v12_generation6_collection_validator(inputs.raw(fixed('post')))(collection,argv,outcome)","v12_generation6_collection_validator(inputs.raw(fixed('post')),V12_G6_COLLECTION_SCHEMA,0)(collection,argv,outcome)\n    need([call['tool_result']['chunk_id']for call in [collection['start'],*collection['collections']]]==['b61bf2','656fe3','27611d'],'exact20696 complete three actual returns')")
   a="    refusal=inputs.doc(V12_G6_ANCHORS['timestamp_refusal'])\n    need(refusal['chunk_id']=='c840e4' and type(refusal['exit_code'])is int and refusal['exit_code']==1 and\n         'ValueError: poll fields' in refusal['output'],'generation6 original timestamp-validator refusal retained')\n"
   s=replacement(s,a,'')
   s=replacement(s,"root['per_poll_local_recorded_utc_available']is False and root['per_poll_clock_chronology_claimed']is False","root['per_poll_local_recorded_utc_available']is True and root['per_poll_clock_chronology_claimed']is True")
   s=replacement(s,'generation6 untimed-poll and archive review scope retained','generation6 strict timed-poll and archive review scope retained')
  text+=s+'\n\n'
 validator=functions['v10_collection_validator'].replace('v10_collection_validator','v12_generation6_collection_validator').replace('V10_FULL_COLLECTION_SCHEMA','V12_G6_COLLECTION_SCHEMA')
 text+=validator+'\n\n'+read(H/'direct-routes.py').decode()+'\n'
 save('v12-routes.py',text)
 checked_map=functions['v10_historical_checked_map']
 checked_map=replacement(checked_map,"legacy['v11_pool_provenance']","legacy['v12_prior_pool_provenance']",1)
 branch="        elif path == V12_POOL_CHECKED_SOURCE and sha == V12_POOL_CHECKED_OLD:\n            provenance = legacy['v12_pool_provenance'](inputs, history)\n            retained = ref(provenance['before_source'])\n            need(same(retained, {'path': V12_POOL_CHECKED_BEFORE, 'sha256': V12_POOL_CHECKED_OLD}),\n                 'exact retained historical5167 Pool source only')\n            inputs.raw(retained)\n"
 checked_map=replacement(checked_map,"        else:\n            inputs.raw",branch+"        else:\n            inputs.raw",1)
 later=functions['later_history'];later=replacement(later,'v11_history_require_activation()','v12_history_require_activation()\n    legacy=dict(legacy);legacy[\'v11_pool_provenance\']=legacy[\'v12_prior_pool_provenance\']',1)
 later=replacement(later,"history['schema']=='persistent_string_promotion_post_disposition_history_v7'","history['schema']=='persistent_string_promotion_post_disposition_history_v12'",1)
 later=replacement(later,"    leaders=list(context['leaders']);", "    v12_history_scope(inputs,history,context)\n    leaders=list(context['leaders']);",1)
 direct="""        if job.get('role')=='direct_linux_job_diagnostic':
            sid=nat(job['session_id'],'direct diagnostic session',True)
            need(sid not in sessions and sid not in indexed,'duplicate direct diagnostic session');sessions.add(sid)
            collection_key=v10_collection_key(job['collection'])
            need(collection_key not in collection_keys,'duplicate direct collected job');collection_keys.add(collection_key)
            direct=v12_direct_diagnostic(inputs,job,legacy,history)
            value=ref(job['receipt_refs'][0]);need(value['path']not in seen,'duplicate direct receipt');seen.add(value['path'])
            began,ended,collected=direct['began'],direct['ended'],direct['collected']
            need(last<=began<=ended<=collected,'direct diagnostic chronological boundary');last=collected
            leaders.append(direct['leader']);pids.update(direct['controls'])
            indexed[sid]={'job':job,'began':began,'collected':collected}
            continue
"""
 later=replacement(later,"    for job in history['jobs']:\n","    for job in history['jobs']:\n"+direct,1)
 later=replacement(later,"        if v11_generation5_job(job):","        if v12_generation6_job(job):\n            collection,outcome=v12_generation6_collected_pair(inputs,job,legacy,history)\n        elif v11_generation5_job(job):",1)
 later=replacement(later,"        pids.update(control)","        if type(job['session_id'])is int and job['session_id']==70628:\n            need(same(sorted(control),v12_failed_job_controls(inputs,job,legacy)),'complete exact failed V6 control union')\n        pids.update(control)",1)
 later=replacement(later,'rc=v11_receipt_exit(inputs,job,value,receipt)','rc=v12_receipt_exit(inputs,job,value,receipt)',1)
 later=replacement(later,"    need(last<=utc(history['recorded_utc']),", "    vectors=inputs.doc(V12_PREFIX_VECTORS)\n    need(same(leaders,vectors['leaders'])and same(sorted(pids),vectors['required_absent_pids']),'exact585/59 complete retained vector closure')\n    need(last<=utc(history['recorded_utc']),",1)
 validate=functions['validate'];validate=replacement(validate,'v11_history_require_activation()','v12_history_require_activation()\n    legacy=dict(legacy);legacy[\'v11_pool_provenance\']=legacy[\'v12_prior_pool_provenance\']',1)
 candidate=source
 for name,new in [('v10_historical_checked_map',checked_map),('later_history',later),('validate',validate)]:candidate=replacement(candidate,functions[name],new,1)
 candidate=replacement(candidate,'0<len(pins)<=8192','0<len(pins)<=16384',1)
 candidate+='\n\n'+text
 ast.parse(candidate);output=save('recovery_operational_v12.draft.py',candidate)
 report={'schema':'persistent_string_promotion_v12_route_source_derivation_v1','baseline':{'path':str(BASE),'sha256':BASE_SHA},'candidate':output,
 'modified_existing_definitions':['Inputs.__init__','v10_historical_checked_map','later_history','validate'],'substitutions':changes,'checked_source_and_metadata':checked,
 'source_only':True,'runtime_payloads_read_or_hashed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 report_ref=save('derivation.json',json.dumps(report,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'candidate':output,'derivation':report_ref,'checked_source_and_metadata_count':len(checked),'full_port_complete':False}))
if __name__=='__main__':main()
