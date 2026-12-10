"""Source-only external exact-buffer guard for frozen 694 outer V6.

After separate review and explicit root authorization only:
selected-python -I -B this-file canonical-root-gate-path root-gate-sha256
This guard authors no gate or destination and infers no future completion.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import sys
import types

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
PYTHON=Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
LAUNCHER=CLOUD/'evidence/launch-persistent-string-promotion-actual-v6.py'
LAUNCHER_SHA='15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'
PLAN=CLOUD/'persistent-string-promotion-launcher-candidate-v6.json'
PLAN_SHA='05d2c445927b22f3e89b2cdd2d86f2598ca6d637ca2483edd8dad52c199ad9be'
REVIEW=CLOUD/'persistent-string-promotion-launcher-root-source-review-v6.json'
REVIEW_SHA='517ffb72df4399fbb7f8408cc1af64e155c8cb0d4288be61a9108bef9097ae90'
PEER=CLOUD/'persistent-string-promotion-launcher-independent-review-v6.json'
PEER_SHA='3977f39a930481b9d933d0fc23688263fa31d45f23447e5b0f8ff248c6ea0ad3'
ACTIVATION=CLOUD/'evidence/persistent-string-promotion-launcher-independent-v6/activation-conditions.json'
ACTIVATION_SHA='6b962cb2a2b7159d83135352e4c33773ad109281e75119537893eaf8f300d5ff'
KNOWN=CLOUD/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json'
KNOWN_SHA='24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6'
HELPERS={'hol_remaining100_snapshot_v2':'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa',
         'linux_job':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}

def require(value,message):
    if not value:raise RuntimeError(message)

def strict_json(data):
    def pairs(items):
        result={}
        for key,value in items:
            require(key not in result,'duplicate JSON key');result[key]=value
        return result
    def constant(token):raise RuntimeError('nonfinite JSON constant')
    def number(token):
        value=float(token);require(math.isfinite(value),'nonfinite JSON number');return value
    return json.loads(data,object_pairs_hook=pairs,parse_constant=constant,parse_float=number)

def same_json(left,right):
    if type(left)is not type(right):return False
    if type(left)is dict:return left.keys()==right.keys()and all(same_json(left[k],right[k])for k in left)
    if type(left)is list:return len(left)==len(right)and all(same_json(a,b)for a,b in zip(left,right))
    return left==right

def identity(value):
    return tuple(getattr(value,key)for key in ('st_dev','st_ino','st_mode','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))

def canonical(path,gate=False):
    raw=str(path)
    require(Path(raw).is_absolute()and str(Path(raw))==raw and '..'not in Path(raw).parts,'canonical absolute input spelling required')
    path=Path(raw)
    if gate:
        require(path.is_relative_to(CLOUD/'evidence')and path!=CLOUD/'evidence','root gate must be inside repository evidence')
    for parent in reversed(path.parents):
        before=parent.lstat()
        require(stat.S_ISDIR(before.st_mode)and not parent.is_symlink()and parent.resolve(strict=True)==parent,'input ancestor must be a canonical real directory')
    before=path.lstat()
    require(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and path.resolve(strict=True)==path,'input must be a canonical single-link regular file')
    return path,before

class BoundInputs:
    def __init__(self):self.inputs={}
    def bind(self,path,digest,retain=True,gate=False):
        require(type(digest)is str and re.fullmatch('[0-9a-f]{64}',digest)is not None,'complete input SHA256 required')
        path,before=canonical(path,gate)
        hashed=hashlib.sha256();chunks=[]
        with path.open('rb')as stream:
            require(identity(os.fstat(stream.fileno()))==identity(before),'input descriptor changed before read')
            while True:
                chunk=stream.read(1024*1024)
                if not chunk:break
                hashed.update(chunk)
                if retain:chunks.append(chunk)
            require(identity(os.fstat(stream.fileno()))==identity(before),'input descriptor changed during read')
        require(identity(path.lstat())==identity(before)and path.resolve(strict=True)==path,'input path changed during read')
        require(hashed.hexdigest()==digest,'input SHA256 changed: '+str(path))
        row=(digest,identity(before))
        require(str(path)not in self.inputs or self.inputs[str(path)]==row,'conflicting or changed input binding')
        self.inputs[str(path)]=row
        return b''.join(chunks)if retain else None
    def json(self,path,digest,gate=False):return strict_json(self.bind(path,digest,gate=gate))
    def descriptor(self,value):
        require(type(value)is dict and set(value)=={'path','sha256'}and type(value['path'])is str,'exact path/hash descriptor required')
        return self.json(value['path'],value['sha256'])
    def map(self,values):
        require(type(values)is dict,'source pin map required')
        for path,digest in values.items():self.bind(path,digest,retain=False)
    def finish(self):
        for raw,(_,expected)in self.inputs.items():
            _,current=canonical(raw)
            require(identity(current)==expected,'bound input changed before dispatch')

def runtime_guard():
    require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated unoptimized Python -I -B required')
    for name,value in os.environ.items():
        require(not value or not(name in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or name.startswith(('LD_','DYLD_'))),'active runtime override: '+name)
    require(Path(sys.executable).resolve(strict=True)==PYTHON,'selected interpreter differs')
    require(all(name not in sys.modules for name in HELPERS),'runtime helper already imported')

def lower_bound(bound,gate,known):
    require(known['schema']=='hol_remaining100_root_recorded_command_lower_bound_v1'and
        type(known['session_id'])is int and known['session_id']==42729 and
        type(known['actual_recorded_commands_at_least'])is int and known['actual_recorded_commands_at_least']==8 and
        known['partial_observation_not_terminal_collection_or_complete_receipt_list']is True and
        known['precommand_zero_receipt_description_incompatible_with_observed_history']is True and
        known['proof_acceptance']is False and known['full_port_complete']is False,'wrong known HOL lower bound')
    rows=known['command_receipts'];require(type(rows)is list and len(rows)==8,'exact eight known receipt rows required')
    known_refs=[{'path':row['path'],'sha256':row['sha256']}for row in rows]
    require(len({row['path']for row in rows})==8,'duplicate known receipt')
    require(gate['schema']=='persistent_string_promotion_root_one_shot_schedule_v2'and gate['issuer']=='root'and
        gate['one_shot']is True and gate['serial_slot_assigned']is True and gate['all_intervening_jobs_listed']is True and
        gate['proof_acceptance']is False and gate['full_port_complete']is False,'root one-shot complete-history gate required')
    require(same_json(gate['plan'],{'path':str(PLAN),'sha256':PLAN_SHA})and
        same_json(gate['launcher'],{'path':str(LAUNCHER),'sha256':LAUNCHER_SHA}),'root gate selects different code')
    jobs=gate['intervening_jobs'];require(type(jobs)is list,'complete intervening job list required')
    selected=[job for job in jobs if type(job)is dict and type(job.get('session_id'))is int and job['session_id']==42729]
    require(len(selected)==1,'exactly one collected HOL42729 job required')
    job=selected[0];refs=job['receipt_refs']
    require(type(refs)is list and len(refs)>=8 and job['all_command_receipts_listed']is True and
        type(job['actual_command_count'])is int and job['actual_command_count']==len(refs)and
        job['unrecorded_child_group_identity']is False and job['root_precommand_diagnosis']is None,'HOL42729 complete actual receipt count required; zero-command diagnosis forbidden')
    require(all(type(ref)is dict and set(ref)=={'path','sha256'}and type(ref['path'])is str and type(ref['sha256'])is str for ref in refs),'invalid later receipt descriptor')
    require(len({ref['path']for ref in refs})==len(refs),'duplicate HOL receipt path')
    require(all(any(same_json(ref,actual)for actual in refs)for ref in known_refs),'known HOL receipt omitted or substituted')
    for ref,row in zip(known_refs,rows):
        receipt=bound.descriptor(ref)
        require(all(same_json(receipt[key],row[key])for key in ('command','leader','started_utc','finished_utc')),'known HOL receipt metadata differs')
        require(receipt['proof_acceptance']is False and receipt['full_port_complete']is False,'known receipt claims proof acceptance')
    # The immutable outer separately validates exact terminal collections,
    # all receipts (including later ones), chronology and fresh group absence.

def main():
    runtime_guard()
    require(len(sys.argv)==3,'exact canonical root gate path and SHA arguments required')
    gate_path,gate_sha=sys.argv[1:]
    bound=BoundInputs()
    bound.bind(PYTHON,PYTHON_SHA,retain=False)
    source=bound.bind(LAUNCHER,LAUNCHER_SHA)
    helpers={name:bound.bind(CLOUD/(name+'.py'),digest)for name,digest in HELPERS.items()}
    plan=bound.json(PLAN,PLAN_SHA)
    review=bound.json(REVIEW,REVIEW_SHA);bound.bind(PEER,PEER_SHA,retain=False)
    activation=bound.json(ACTIVATION,ACTIVATION_SHA)
    require(review['source_review_passed']is True and same_json(review['blocking_findings'],[])and review['execution_authorization']is False,'source-only outer root clearance required')
    require(same_json(review['activation_conditions'],{'path':str(ACTIVATION),'sha256':ACTIVATION_SHA})and
        activation['actual42729_zero_command_branch_forbidden']is True and
        activation['exact_collected_terminal_and_all_later_jobs_required']is True,'outer activation conditions differ')
    gate=bound.json(gate_path,gate_sha,gate=True)
    known=bound.json(KNOWN,KNOWN_SHA);lower_bound(bound,gate,known)
    bound.map(plan['source_pins']);bound.map(review['checked_files'])
    recipe=bound.descriptor(plan['recipe'])
    bound.descriptor(plan['independent_recipe_review'])
    recipe_review=bound.descriptor(plan['root_recipe_review'])
    concrete=bound.descriptor(plan['concrete_recipe'])
    require(type(recipe_review['checked_inputs'])is int and recipe_review['checked_inputs']==986 and
        len(recipe_review['checked_files'])==986,'exact reviewed recipe source map required')
    bound.map(recipe_review['checked_files'])
    for record in (recipe,recipe_review,concrete):require(record['execution_authorization']is False,'source recipe cannot authorize execution')
    bound.bind(recipe['command_argv'][1],plan['driver_sha256'],retain=False)
    bound.bind(recipe['outer_request_expected']['plan'],recipe['plan_sha256'],retain=False)
    bound.bind(recipe['outer_request_expected']['source_pins'],recipe['source_pins_sha256'],retain=False)
    bound.bind(concrete['expected_request']['path'],plan['expected_request_sha256'],retain=False)
    bound.finish()
    # Freeze the imported implementations in memory before the unchanged outer
    # uses normal imports. Its subsequent file hashes still fail on changes.
    for name,content in helpers.items():
        require(name not in sys.modules,'helper module appeared before dispatch')
        module=types.ModuleType(name);module.__file__=str(CLOUD/(name+'.py'))
        sys.modules[name]=module
        exec(compile(content,module.__file__,'exec',dont_inherit=True,optimize=0),module.__dict__)
    sys.argv=[str(LAUNCHER),'--root-scheduling-gate',gate_path,'--root-scheduling-gate-sha256',gate_sha]
    exec(compile(source,str(LAUNCHER),'exec',dont_inherit=True,optimize=0),
         {'__name__':'__main__','__file__':str(LAUNCHER)})


# Additive fragment: no V6 global, class or function is rebound.
import datetime as V7_datetime

V7_PLAN = CLOUD/'persistent-string-promotion-launcher-candidate-v10.json'
V7_PLAN_SHA = 'a00b9adec7310d61dc34be81f20cfa4b6b995af12998e7c8253ab596d14f53eb'
V7_OUTER = CLOUD/'evidence/launch-persistent-string-promotion-actual-v10.py'
V7_OUTER_SHA = '790d5c14700c0746ba3578c870171632a3f58c6612402ce49c21e694aafda2e7'
V7_REVIEW = CLOUD/'persistent-string-promotion-recovery-root-source-review-v10.json'
V7_MODULES = {'recovery': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py', 'sha256': '424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685'}, 'post': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py', 'sha256': '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'}, 'peer': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py', 'sha256': 'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3'}, 'capture': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-capture-source-v2/capture.py', 'sha256': '9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'}}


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


"""Exact source-only V10 migration fragment, embedded in guard and outer.

No filesystem/process access. Callers supply their existing authenticated reader.
The historical view never writes observations or changes canonical input maps.
"""
V10_OLD_SOURCE='/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0Loop.v'
V10_BEFORE_SOURCE='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'
V10_OLD_SHA='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
V10_NEW_SHA='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
V10_FAILED_BUILD_SOURCE='/workspace/.proof-native/linux-persistent-string-promotion-v4/AguaLArenaPoolCopy0Loop.v'
V10_MANIFEST='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v4/archive-manifest.json'
V10_INCIDENT={'path':'/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation4-independent-fixture-incident-root-v1.json','sha256':'04b3692973e7068bc8aabac855d77ea500c0c4288fa5ee7d5e031e3c07af6f73'}

def v10_ref(value):
    require(type(value)is dict and set(value)=={'path','sha256'} and type(value['path'])is str and
            Path(value['path']).is_absolute() and str(Path(value['path']))==value['path'] and
            '..' not in Path(value['path']).parts and type(value['sha256'])is str and
            re.fullmatch('[0-9a-f]{64}',value['sha256'])is not None,'V10 exact canonical descriptor')
    return value

def v10_doc(reader,value):
    value=v10_ref(value);return reader.json(value['path'],value['sha256'])

def v10_rejected_fixture(reader,history):
    value=v10_doc(reader,V10_INCIDENT)
    require(value['schema']=='generation4_independent_fixture_scope_incident_root_disposition_v1' and value['issuer']=='root' and
            type(value['actual_tool_session'])is int and value['actual_tool_session']==17581 and
            value['actual_terminal_chunk']=='df5bad' and type(value['actual_terminal_exit_code'])is int and
            value['actual_terminal_exit_code']==1 and value['actual_tool_return_collected']is True,'V10 retained rejected fixture identity')
    for key in ('authorized_source_only_scope_respected','subprocess_fork_or_thread_created_by_fixture','production_worker_main_invoked',
                'ordinary_linux_job_receipt_available','pid_or_group_identity_available','fabricated_process_identity',
                'original_source_or_build_mutated_by_reviewed_fixture','temporary_archive_retained','actual_preservation_accepted','proof_acceptance','full_port_complete'):
        require(value[key]is False,'V10 rejected fixture cannot gain command/proof authority')
    require(all(j.get('session_id')!=17581 for j in history['jobs']),'V10 rejected fixture cannot become a fabricated command job')
    controls=value['checked_source_and_failure_records']
    require(type(controls)is list and len(controls)==4,'V10 complete retained rejected fixture controls')
    for ref in controls:
        ref=v10_ref(ref)
        if hasattr(reader,'file'):reader.file(ref['path'],ref['sha256'])
        else:reader.bind(ref['path'],ref['sha256'],retain=False)

def v10_provenance(reader,history):
    """Require retained archive provenance before any old source redirection.

    This is an additional source-membership check. The complete unchanged
    later_history predicate still validates every job, receipt and preservation
    review; this function is never substituted for it.
    """
    require(type(history)is dict and type(history.get('jobs'))is list,'V10 explicit retained job history')
    v10_rejected_fixture(reader,history)
    jobs=[j for j in history['jobs'] if type(j)is dict and type(j.get('session_id'))is int and j['session_id']==35992]
    require(len(jobs)==1,'V10 exact failed V4 session required')
    job=jobs[0]
    require(job['role']=='ordinary_proof_or_audit' and type(job['exit_code'])is int and job['exit_code']==1 and
            job['actual_command_count']==113 and type(job['actual_command_count'])is int and
            type(job['receipt_refs'])is list and len(job['receipt_refs'])==113 and
            job['all_command_receipts_listed']is True,'V10 complete failed V4 command history')
    record=v10_doc(reader,job['preservation'])
    require(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root' and
            type(record['failed_session'])is int and record['failed_session']==35992 and
            same_json(record['failed_collection'],job['collection']),'V10 failed generation preservation identity')
    for key in ('whole_generation_preserved','originals_unchanged'):require(record[key]is True,'V10 preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(record[key]is False,'V10 preservation cannot grant origin/proof authority')
    manifest_ref=v10_ref(record['whole_generation_manifest']);require(manifest_ref['path']==V10_MANIFEST,'V10 fixed whole V4 manifest path')
    manifest=v10_doc(reader,manifest_ref)
    require(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v4' and
            type(manifest['outer_session'])is int and manifest['outer_session']==35992 and
            type(manifest['outer_exit_code'])is int and manifest['outer_exit_code']==1 and
            manifest['source_before_sha256']==V10_OLD_SHA,'V10 archived failed source identity')
    for key in ('whole_generation_preserved','originals_unchanged','single_gzip_envelope_crc_size_eof_checked'):
        require(manifest[key]is True,'V10 archived generation incomplete')
    for key in ('usable_as_origin','kernel_executed','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker'):
        require(manifest[key]is False,'V10 archived generation widens authority')
    archive=manifest['archive'];require(type(archive)is dict and set(archive)=={'path','sha256','bytes'} and
            type(archive['bytes'])is int and archive['bytes']>0,'V10 whole archive descriptor')
    archive_ref=v10_ref({k:archive[k]for k in ('path','sha256')})
    parent=Path(V10_MANIFEST).parent
    require(archive_ref['path']==str(parent/'whole-failed-generation.tar.gz'),'V10 whole archive path')
    before_ref={'path':str(parent/'inventory-before.json'),'sha256':manifest['inventory_before_sha256']}
    after_ref={'path':str(parent/'inventory-after.json'),'sha256':manifest['inventory_after_sha256']}
    before=v10_doc(reader,before_ref);after=v10_doc(reader,after_ref)
    require(same_json(before,after),'V10 whole generation inventory changed')
    for name,path in [('generation/AguaLArenaPoolCopy0Loop.v',V10_FAILED_BUILD_SOURCE),
                      ('controls/'+V10_OLD_SOURCE.lstrip('/'),V10_OLD_SOURCE)]:
        row=before.get(name)
        require(type(row)is dict and row.get('path')==path and row.get('kind')=='file' and
                row.get('sha256')==V10_OLD_SHA,'V10 missing exact historical source member')
    require(type(manifest['pins'])is dict and manifest['pins'].get(V10_OLD_SOURCE)==V10_OLD_SHA and
            manifest['pins'].get(V10_FAILED_BUILD_SOURCE)==V10_OLD_SHA,'V10 manifest omits historical source pins')
    review=v10_doc(reader,record['independent_review'])
    require(review['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
            type(review['reviewer'])is str and review['reviewer'].strip() and review['reviewer']!='root' and
            same_json(review['whole_generation_manifest'],manifest_ref) and same_json(review['failed_collection'],job['collection']) and
            same_json(review['blocking_findings'],[]),'V10 independent preservation provenance')
    for key in ('whole_generation_preserved','originals_unchanged'):require(review[key]is True,'V10 independent preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(review[key]is False,'V10 independent preservation scope')
    require(type(review['checked_files'])is dict and all(review['checked_files'].get(v['path'])==v['sha256']
            for v in (manifest_ref,archive_ref,before_ref,after_ref)),'V10 preservation review omits archive/inventory provenance')
    return {'schema':'persistent_string_promotion_v10_historical_source_provenance_v1',
            'manifest':manifest_ref,'archive':archive_ref,
            'before_source':{'path':V10_BEFORE_SOURCE,'sha256':V10_OLD_SHA}}

class V10HistoricalSourceView:
    """One historical expected-digest substitution, never a physical alias."""
    def __init__(self,reader,mode,provenance):
        require(mode in ('bound','snapshot'),'V10 explicit reader interface')
        require(type(provenance)is dict and set(provenance)=={'schema','manifest','archive','before_source'} and
                provenance['schema']=='persistent_string_promotion_v10_historical_source_provenance_v1' and
                same_json(provenance['before_source'],{'path':V10_BEFORE_SOURCE,'sha256':V10_OLD_SHA}) and
                v10_ref(provenance['manifest'])['path']==V10_MANIFEST and
                v10_ref(provenance['archive'])['path']==str(Path(V10_MANIFEST).parent/'whole-failed-generation.tar.gz'),
                'V10 exact archived historical-source provenance required')
        self.reader=reader;self.mode=mode
        self.file(V10_BEFORE_SOURCE,V10_OLD_SHA)
        self.file(provenance['archive']['path'],provenance['archive']['sha256'])
    def selected(self,path,digest):
        path=str(path)
        if path==V10_OLD_SOURCE:
            require(digest==V10_OLD_SHA and type(digest)is str,'V10 historical source requires exact old digest')
            return V10_BEFORE_SOURCE
        require(path!=V10_BEFORE_SOURCE or digest==V10_OLD_SHA,'V10 retained source digest differs')
        return path
    def file(self,path,digest=None):
        selected=self.selected(path,digest)
        if self.mode=='bound':self.reader.bind(selected,digest,retain=False);return digest
        return self.reader.file(selected,digest)
    def bind(self,path,digest,retain=True,gate=False):
        require(self.mode=='bound' and gate is False,'V10 historical view only supports ordinary bound inputs')
        return self.reader.bind(self.selected(path,digest),digest,retain=retain,gate=False)
    def json(self,path,digest=None):return self.reader.json(self.selected(path,digest),digest)
    def descriptor(self,value):value=v10_ref(value);return self.json(value['path'],value['sha256'])
    def map(self,values):
        require(type(values)is dict,'V10 explicit historical map')
        for path,digest in values.items():self.file(path,digest)

def v10_current_plan(historical,recovery,recipe):
    """Only current source/recipe fields change; predecessor evidence is preserved."""
    require(same_json(recovery['recipe'],recovery['current_recipe']) and
            recipe['schema']=='persistent_string_promotion_v5_recovery_source_plan_v1','V10 fixed V5 recipe')
    answer=dict(historical)
    answer.update(recipe=recovery['current_recipe'],concrete_recipe=recipe['concrete_recipe'],
        command_argv=recipe['command_argv'],expected_request_sha256=recipe['expected_request']['sha256'],
        build=recipe['destinations']['build'],outer_log=recipe['destinations']['log'],
        outer_evidence=recipe['destinations']['outer_evidence'])
    require(same_json(answer['resource_contract'],recipe['resource_contract']) and
            answer['driver_sha256']==recipe['producer']['sha256'] and
            answer['partial_certificate_sha256']==recipe['baseline_partial_result']['sha256'] and
            answer['expected_reuse']==recipe['expected_reuse']==577 and
            answer['expected_fresh']==recipe['expected_fresh']==117,'V10 preserved producer/origin/resources')
    return answer

def v10_verify_current_recipe(snapshot,recovery,historical,provenance):
    """Run the entire old recipe predicate on explicit retained history, then V5."""
    old=verify_recipe(V10HistoricalSourceView(snapshot,'snapshot',provenance),historical)
    recipe=v10_doc(snapshot,recovery['current_recipe']);current=v10_current_plan(historical,recovery,recipe)
    concrete=v10_doc(snapshot,recipe['concrete_recipe']);request=v10_doc(snapshot,recipe['expected_request'])
    for record in (recipe,concrete):
        for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready'):
            require(record[key]is False,'V10 source recipe cannot authorize runtime')
    for key in ('actual_job_started','proof_tools_executed','proof_lock_acquired','failed_v4_generation_reusable_or_accepted'):
        require(recipe[key]is False,'V10 V5 recipe widens historical/runtime scope')
    require(type(recipe['actual_anchors'])is dict and len(recipe['actual_anchors'])==10 and
            all(v is None for v in recipe['actual_anchors'].values()),'V10 future actual anchors must remain null')
    for key in ('source_modules','expected_recursive_kernel_modules'):require(type(recipe[key])is int and recipe[key]==694,'V10 module closure')
    require(type(recipe['import_edges'])is int and recipe['import_edges']==6675,'V10 import closure')
    require(concrete['schema']=='persistent_string_promotion_v5_inert_recipe_v1' and concrete['cwd']==str(ROOT) and
            same_json(concrete['producer_argv'],recipe['command_argv']) and same_json(concrete['resource_contract'],historical['resource_contract']) and
            same_json(concrete['environment'],{'PYTHONDONTWRITEBYTECODE':'1'}) and
            same_json(concrete['python_historical_identity'],old['python']),'V10 concrete recipe contract')
    for key in ('serial_slot_assigned','outer_launcher_created','fresh_paths_inspected_or_created','python_identity_rechecked_now'):
        require(concrete[key]is False,'V10 inert concrete recipe')
    for key in ('producer','plan','pins','expected_request'):require(same_json(concrete[key],recipe[key]),'V10 concrete descriptor '+key)
    require(concrete['fresh_build']==recipe['destinations']['build'] and concrete['proposed_outer_log']==recipe['destinations']['log'] and
            concrete['proposed_outer_evidence']==recipe['destinations']['outer_evidence'] and
            concrete['proposed_boundary_outputs']==recipe['destinations']['boundary_outputs'],'V10 exact fresh destinations')
    require(recipe['destinations']['build']=='/workspace/.proof-native/linux-persistent-string-promotion-v5' and
            recipe['destinations']['log']=='/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v5.log' and
            recipe['destinations']['outer_evidence']==str(CLOUD/'evidence/persistent-string-promotion-actual-launch-v5') and
            recipe['destinations']['boundary_outputs']==str(CLOUD/'evidence/persistent-string-promotion-boundary-bindings-v5'),
            'V10 fresh V5 generation paths')
    expected=dict(old['outer_request_expected']);expected.update(build=recipe['destinations']['build'],
            plan=recipe['plan']['path'],source_pins=recipe['pins']['path'])
    require(same_json(request,expected),'V10 exact original request types except three V5 paths')
    raw=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    require(hashlib.sha256(raw).hexdigest()==recipe['expected_request']['sha256'],'V10 literal expected request bytes')
    argv=list(old['command_argv'])
    for flag,path in (('--build',request['build']),('--plan',request['plan']),('--source-pins',request['source_pins'])):
        require(argv.count(flag)==1,'V10 unique fixed producer flag');argv[argv.index(flag)+1]=path
    require(same_json(argv,recipe['command_argv']) and same_json(argv,recovery['command_argv']),'V10 unchanged exact producer argv apart from three paths')
    delta=v10_doc(snapshot,recipe['source_delta']);new_plan=v10_doc(snapshot,recipe['plan']);new_pins=v10_doc(snapshot,recipe['pins'])
    old_plan=v10_doc(snapshot,delta['old_plan']);old_pins=v10_doc(snapshot,delta['old_pins'])
    require(delta['only_changed_module']=='AguaLArenaPoolCopy0Loop' and delta['old_source_sha256']==V10_OLD_SHA and
            delta['new_source_sha256']==V10_NEW_SHA and delta['all_other_source_hashes_and_imports_unchanged']is True and
            same_json(delta['new_plan'],recipe['plan']) and same_json(delta['new_pins'],recipe['pins']) and
            delta['old_plan']['sha256']==old['plan_sha256'] and delta['old_pins']['sha256']==old['source_pins_sha256'],
            'V10 exact one-module source migration')
    expected_plan=json.loads(json.dumps(old_plan,allow_nan=False));expected_plan['modules']['AguaLArenaPoolCopy0Loop']['sha256']=V10_NEW_SHA
    expected_pins=dict(old_pins);expected_pins['AguaLArenaPoolCopy0Loop']=V10_NEW_SHA
    require(old_pins['AguaLArenaPoolCopy0Loop']==V10_OLD_SHA and same_json(new_plan,expected_plan) and
            same_json(new_pins,expected_pins) and len(new_pins)==len(new_plan['modules'])==len(new_plan['order'])==694 and
            sum(len(row['imports'])for row in new_plan['modules'].values())==6675,'V10 all other693 sources/imports unchanged')
    for name,row in new_plan['modules'].items():
        require(row['sha256']==new_pins[name],'V10 dependency/source pin mismatch')
        snapshot.file(ROOT/row['path'],row['sha256'])
    snapshot.file(recipe['producer']['path'],recipe['producer']['sha256'])
    snapshot.file(recipe['baseline_partial_result']['path'],recipe['baseline_partial_result']['sha256'])
    reuse=v10_doc(snapshot,recipe['reuse_derivation'])
    require(reuse['reuse_count']==577 and type(reuse['reuse_count'])is int and reuse['fresh_count']==117 and type(reuse['fresh_count'])is int and
            len(reuse['reuse_in_new_topological_order'])==577 and len(reuse['fresh_compile_in_order'])==117 and
            len(set(reuse['reuse_in_new_topological_order']+reuse['fresh_compile_in_order']))==694 and
            set(reuse['reuse_in_new_topological_order']+reuse['fresh_compile_in_order'])==set(new_plan['order']),
            'V10 complete original577/fresh117 source partition')
    for key in ('actual_origin_receipt_chain_replayed','current_original_artifact_bytes_rehashed','failed_extension_reuse_authorized','proof_acceptance','full_port_complete'):
        require(reuse[key]is False,'V10 source-only reuse is not actual origin acceptance')
    recipe=dict(recipe);recipe['python']=old['python']
    return current,recipe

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
            review['schema']=='persistent_string_promotion_recovery_root_source_review_v10' and review['issuer']=='root'and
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
    require(plan['schema']=='persistent_string_promotion_recovery_source_plan_v10'and same_json(plan['modules'],V7_MODULES),'V7 exact module source plan')
    v7_source_authority(probe,gate,plan)
    outer=probe.bind(V7_OUTER,V7_OUTER_SHA)
    helpers={name:probe.bind(CLOUD/(name+'.py'),digest)for name,digest in HELPERS.items()}
    buffers={name:probe.bind(value['path'],value['sha256'])for name,value in V7_MODULES.items()}
    probe.map(plan['source_inputs'])
    provenance=v10_provenance(probe,v10_doc(probe,gate['post_disposition_history']))
    v7_bind_base_source_closure(V10HistoricalSourceView(probe,'bound',provenance));probe.finish()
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


if __name__=='__main__':main_v7()
