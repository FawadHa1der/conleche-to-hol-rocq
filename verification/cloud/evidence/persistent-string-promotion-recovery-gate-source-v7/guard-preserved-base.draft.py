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

if __name__=='__main__':
    raise SystemExit('Unfrozen V7 base scaffold only; unresolved interfaces forbid dispatch')
