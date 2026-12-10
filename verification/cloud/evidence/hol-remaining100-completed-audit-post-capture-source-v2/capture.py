"""SOURCE-ONLY proposal: finite root capture and pure post-validator, no child process.

Only root may activate the separately reviewed concrete manifest. No audit,
compiler, archive, process scan, scheduling permission or disposition is issued.
"""
import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
SOURCE = CLOUD / 'evidence/hol-remaining100-completed-audit-post-capture-source-v2/capture.py'
LOADER = SOURCE.parent / 'exact-buffer-loader.py'
BINDING = CLOUD / 'evidence/hol-remaining100-completed-audit-post-capture-binding-v1'
PLAN = BINDING / 'capture-plan.json'
REVIEW = BINDING / 'root-capture-plan-review.json'
OUT = CLOUD / 'evidence/hol-remaining100-completed-audit-post-capture-actual-v1'
OBSERVATION = OUT / 'root-evidence-observation.json'
VALIDATOR = CLOUD / 'evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
VALIDATOR_SHA = '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'
VALIDATOR_REVIEW = CLOUD / 'hol-remaining100-completed-audit-post-root-source-review-v2.json'
VALIDATOR_REVIEW_SHA = '22e3ae90a22bad39fed519ddbbd9cb74e9ed4be1fb0c7ddc5a17ba97c53cea37'
SELECTED_PYTHON = Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
SELECTED_PYTHON_SHA = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
MAX_FILES, MAX_FILE_BYTES, MAX_TOTAL_BYTES, MAX_JSON_BYTES = 4096, 256*2**20, 2**30, 64*2**20
SCOPE = 'finite_retained_completed_auditor_bytes_only_not_proof_or_compiler_admission'


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def strict_json(data):
    require(type(data) is bytes and len(data) <= MAX_JSON_BYTES, 'JSON byte cap')
    def pairs(rows):
        value = {}
        for key, item in rows:
            require(key not in value, 'duplicate JSON key')
            value[key] = item
        return value
    def floating(value):
        value = float(value)
        require(math.isfinite(value), 'nonfinite JSON float')
        return value
    def reject(value):
        raise ValueError('nonfinite JSON constant ' + value)
    return json.loads(data.decode('utf-8'), object_pairs_hook=pairs, parse_float=floating, parse_constant=reject)


def path(value):
    require(type(value) is str and value.startswith('/') and str(Path(value)) == value and '..' not in Path(value).parts,
            'canonical absolute path required')
    p = Path(value)
    require(p.is_relative_to(CLOUD) or p.is_relative_to('/workspace/.proof-native') or p == SELECTED_PYTHON,
            'path outside finite evidence roots or exact selected interpreter')
    require(p not in (CLOUD, Path('/workspace/.proof-native')), 'root is not an input leaf')
    return value


def descriptor(value):
    require(type(value) is dict and set(value) == {'path', 'sha256'}, 'closed descriptor')
    path(value['path'])
    require(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}', value['sha256']) is not None, 'SHA256 required')
    if value['path'] == str(SELECTED_PYTHON):
        require(value['sha256'] == SELECTED_PYTHON_SHA, 'selected interpreter hash differs')
    return value


def pin_map(value):
    require(type(value) is dict and 0 < len(value) <= MAX_FILES, 'finite nonempty pin map required')
    for p, h in value.items():
        descriptor({'path': p, 'sha256': h})
    return value


def timestamp(value):
    require(type(value) is str, 'timestamp type')
    instant = datetime.datetime.fromisoformat(value)
    require(instant.utcoffset() == datetime.timedelta(0), 'UTC required')
    return instant


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def check_binding(plan, review, plan_ref, source_ref, loader_ref):
    require(set(plan) == set('schema issuer recorded_utc capsule input_refs source_review capture_directory '
            'expected_membership scope proof_acceptance full_port_complete'.split()), 'plan fields')
    require(plan['schema'] == 'hol_completed_audit_post_capture_plan_v1' and plan['issuer'] == 'root'
            and plan['capture_directory'] == str(OUT) and plan['scope'] == SCOPE, 'capture plan origin')
    require(set(review) == set('schema issuer recorded_utc plan validator_source_review helper_source loader_source '
            'checked_files source_review_passed blocking_findings execution_authorization proof_acceptance full_port_complete'.split()), 'review fields')
    require(review['schema'] == 'hol_completed_audit_post_capture_plan_root_review_v1' and review['issuer'] == 'root'
            and review['source_review_passed'] is True and review['blocking_findings'] == []
            and review['execution_authorization'] is False, 'root finite plan review required')
    for value in (plan, review):
        require(value['proof_acceptance'] is False and value['full_port_complete'] is False, 'acceptance flag')
    require(timestamp(plan['recorded_utc']) <= timestamp(review['recorded_utc']), 'plan/review order')
    require(review['plan'] == plan_ref and review['helper_source'] == source_ref and review['loader_source'] == loader_ref,
            'reviewed source/plan differs')
    require(descriptor(plan['source_review']) == {'path':str(VALIDATOR_REVIEW),'sha256':VALIDATOR_REVIEW_SHA}
            and review['validator_source_review'] == plan['source_review'], 'post-validator source review differs')
    pins = pin_map(plan['input_refs'])
    for ref in (source_ref, loader_ref, plan['source_review'], {'path':str(VALIDATOR),'sha256':VALIDATOR_SHA}):
        require(pins.get(ref['path']) == ref['sha256'], 'required source pin missing')
    require(review['checked_files'] == {**pins, plan_ref['path']:plan_ref['sha256']}, 'review must bind exact finite manifest')
    capsule = plan['capsule']
    require(set(capsule) == {'schema', 'refs', 'expected_outer_argv'} and capsule['schema'] == 'hol_remaining100_completed_audit_post_inputs_v1', 'capsule schema')
    require(capsule['refs'].get('root_evidence_observation') is None, 'observation must remain late-bound')
    for key, ref in capsule['refs'].items():
        if key == 'root_evidence_observation':
            continue
        descriptor(ref)
        require(pins.get(ref['path']) == ref['sha256'], 'capsule input missing from manifest')
    require(all(not Path(p).is_relative_to(OUT) and p not in (str(PLAN),str(REVIEW)) for p in pins), 'input/output or control overlap')
    return pins


def identity(st):
    return {'device':st.st_dev,'inode':st.st_ino,'mode':st.st_mode,'nlink':st.st_nlink,'size':st.st_size,
            'mtime_ns':st.st_mtime_ns,'ctime_ns':st.st_ctime_ns}


class FiniteCapture:
    def __init__(self, allowed):
        self.allowed = dict(pin_map(allowed))
        self.buffers, self.leaves, self.parents = {}, {}, {}
        self.total = 0

    def ancestors(self, leaf):
        for parent in reversed(leaf.parents):
            st = parent.lstat()
            require(stat.S_ISDIR(st.st_mode) and parent.resolve(strict=True) == parent, 'noncanonical ancestor')
            value = (st.st_dev,st.st_ino,st.st_mode,st.st_nlink)
            require(str(parent) not in self.parents or self.parents[str(parent)] == value, 'ancestor identity changed')
            self.parents[str(parent)] = value

    def read(self, name, retain=True):
        require(name in self.allowed, 'undeclared capture read')
        leaf = Path(path(name)); self.ancestors(leaf)
        before = leaf.lstat()
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= MAX_FILE_BYTES, 'regular single-link bounded leaf required')
        initial = identity(before)
        require(name not in self.leaves or self.leaves[name] == initial, 'leaf identity changed')
        if name not in self.leaves:
            self.total += before.st_size
            require(self.total <= MAX_TOTAL_BYTES, 'finite capture total byte cap')
        fd = os.open(leaf, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
        try:
            require(identity(os.fstat(fd)) == initial, 'leaf changed before byte read')
            h, blocks, count = hashlib.sha256(), [], 0
            while True:
                block = os.read(fd, 2**20)
                if not block:
                    break
                count += len(block); require(count <= before.st_size, 'leaf grew during read')
                h.update(block)
                if retain: blocks.append(block)
            require(count == before.st_size and identity(os.fstat(fd)) == initial, 'leaf changed during read')
        finally:
            os.close(fd)
        require(identity(leaf.lstat()) == initial and h.hexdigest() == self.allowed[name], 'leaf/hash changed')
        self.ancestors(leaf); self.leaves[name] = initial
        if retain:
            self.buffers[name] = b''.join(blocks)
            return self.buffers[name]

    def membership(self, expected, recipe, receipt_ref):
        attempt = Path(receipt_ref['path']).parent
        required = {recipe['job_evidence']:[attempt.name],
                    str(attempt):sorted(['request.json','admission.json','command.log','samples.jsonl','final-memory.json','receipt.json']),
                    recipe['audit_directory']:['admission.json','completed-audit.json']}
        require(expected == required and str(attempt.parent) == recipe['job_evidence'], 'exact three-directory inventory required')
        for directory, names in required.items():
            target = Path(directory); self.ancestors(target / '.inventory-placeholder')
            with os.scandir(target) as entries:
                rows = list(entries)
            require(sorted(row.name for row in rows) == names, 'directory membership changed')
            for row in rows:
                st = row.stat(follow_symlinks=False)
                require((stat.S_ISDIR(st.st_mode) if directory == recipe['job_evidence'] else stat.S_ISREG(st.st_mode) and st.st_nlink == 1), 'unexpected inventory member kind')
        return required

    def finish(self):
        require(set(self.buffers) == set(self.allowed), 'incomplete finite byte capture')
        for name in sorted(self.allowed): self.read(name, retain=False)
        for name, before in self.parents.items():
            p=Path(name); st=p.lstat()
            require((st.st_dev,st.st_ino,st.st_mode,st.st_nlink) == before and p.resolve(strict=True)==p, 'final ancestor changed')
        return {name:{'before':row,'after':row} for name,row in self.leaves.items()}


def save(name, value):
    data=encoded(value)
    with open(OUT / name, 'xb') as stream:
        stream.write(data); stream.flush(); os.fsync(stream.fileno())
    return data


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan-sha256',required=True); parser.add_argument('--review-sha256',required=True)
    args=parser.parse_args()
    source_ref,loader_ref=globals().get('_SOURCE_REF'),globals().get('_LOADER_REF')
    require(descriptor(source_ref)['path']==str(SOURCE) and descriptor(loader_ref)['path']==str(LOADER), 'exact-buffer loader required')
    plan_ref={'path':str(PLAN),'sha256':args.plan_sha256}; review_ref={'path':str(REVIEW),'sha256':args.review_sha256}
    bootstrap=FiniteCapture({plan_ref['path']:plan_ref['sha256'],review_ref['path']:review_ref['sha256']})
    plan=strict_json(bootstrap.read(str(PLAN))); review=strict_json(bootstrap.read(str(REVIEW)))
    pins=check_binding(plan,review,plan_ref,source_ref,loader_ref)
    require(not os.path.lexists(OUT) and OUT.parent.resolve(strict=True)==OUT.parent, 'fresh capture generation required')
    OUT.mkdir()
    try:
        started=now(); capture=FiniteCapture({**pins,str(PLAN):plan_ref['sha256'],str(REVIEW):review_ref['sha256']})
        for name in sorted(capture.allowed):capture.read(name)
        require(strict_json(capture.buffers[str(PLAN)])==plan and strict_json(capture.buffers[str(REVIEW)])==review,'controls changed')
        capsule=strict_json(encoded(plan['capsule']))
        require(sha(capture.buffers[str(VALIDATOR)])==VALIDATOR_SHA,'validator source differs')
        validator={'__name__':'_captured_post_validator','__file__':str(VALIDATOR)}
        exec(compile(capture.buffers[str(VALIDATOR)],str(VALIDATOR),'exec',dont_inherit=True,optimize=0),validator)
        require(set(capsule['refs'])==set(validator['REF_KEYS']),'exact validator descriptor names')
        source_review=strict_json(capture.buffers[plan['source_review']['path']])
        require(source_review['schema']=='hol_remaining100_completed_audit_post_root_source_review_v2'
                and source_review['issuer']=='root' and source_review['source_review_passed'] is True
                and source_review['blocking_findings']==[],'validator source not root-cleared')
        for key in ('execution_authorization','proof_acceptance','full_port_complete'):require(source_review[key] is False,'source clearance authority')
        require(source_review['checked_files'].get(str(VALIDATOR))==VALIDATOR_SHA,'validator clearance omitted source')
        for name,h in pin_map(source_review['checked_files']).items():
            require(pins.get(name)==h,'post source clearance omitted from finite manifest')
        recipe=strict_json(capture.buffers[capsule['refs']['recipe']['path']])
        membership=capture.membership(plan['expected_membership'],recipe,capsule['refs']['linux_job_receipt'])
        observations=capture.finish()
        require(capture.membership(plan['expected_membership'],recipe,capsule['refs']['linux_job_receipt'])==membership,'final membership differs')
        observation={'schema':'hol_remaining100_completed_audit_root_evidence_observation_v1','issuer':'root',
            'started_utc':started,'finished_utc':now(),'input_refs':capture.allowed,'input_observations':observations,
            'directory_membership':membership,'all_inputs_reread_unchanged':True,'all_required_memberships_complete':True,
            'proof_acceptance':False,'full_port_complete':False}
        observation_bytes=save('root-evidence-observation.json',observation)
        capsule['refs']['root_evidence_observation']={'path':str(OBSERVATION),'sha256':sha(observation_bytes)}
        save('post-inputs.json',capsule)
        capture.buffers[str(OBSERVATION)]=observation_bytes
        result=validator['validate'](capsule,capture.buffers)
        result_bytes=save('validator-result.json',result)
        summary={'schema':'hol_completed_audit_post_capture_result_v1','status':'finite_capture_and_pure_validation_passed_pending_actual_peer',
            'plan':plan_ref,'root_plan_review':review_ref,'helper_source':source_ref,'loader_source':loader_ref,
            'validator':{'path':str(VALIDATOR),'sha256':VALIDATOR_SHA},'observation':capsule['refs']['root_evidence_observation'],
            'validator_result':{'path':str(OUT/'validator-result.json'),'sha256':sha(result_bytes)},
            'captured_file_count':len(capture.allowed),'captured_total_bytes':capture.total,
            'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
            'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
        save('capture-summary.json',summary); print(json.dumps(summary,sort_keys=True,separators=(',',':')),flush=True)
    except BaseException as error:
        save('capture-failure.json',{'schema':'hol_completed_audit_post_capture_failure_v1','recorded_utc':now(),
            'exception':type(error).__name__+': '+str(error),'plan':plan_ref,'root_plan_review':review_ref,
            'proof_acceptance':False,'full_port_complete':False})
        raise

if __name__=='__main__':main()
