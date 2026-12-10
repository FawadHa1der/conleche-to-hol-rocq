"""Root finite manifest assembly after the actually collected auditor terminal."""
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import shlex
import stat

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence'
B = E / 'hol-remaining100-completed-audit-post-capture-binding-v1'
OUT = E / 'hol-remaining100-completed-audit-post-capture-actual-v1'
A = E / 'hol-remaining100-completed-audit-activation-v3'
O = E / 'hol-remaining100-completed-audit-outer-v3'
S = E / 'hol-remaining100-completed-audit-post-capture-source-v2'
ATTEMPT = Path('/workspace/.proof-native/hol-remaining100-completed-audit-jobs-v3/20261210T170811-4787ebc0c0cd4e8096106dee285dd783')
pins, sizes = {}, {}


def need(value, message):
    if not value:
        raise ValueError(message)


def pin(path, expected=None):
    path = Path(path)
    need(path.is_absolute() and path.resolve(strict=True) == path, 'canonical input')
    need(path.is_relative_to(C) or path.is_relative_to('/workspace/.proof-native')
         or str(path) == '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12',
         'finite input roots')
    a = path.lstat()
    need(stat.S_ISREG(a.st_mode) and a.st_nlink == 1 and a.st_size <= 256*2**20,
         'regular single-link bounded input')
    with path.open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    b = path.lstat()
    need(all(getattr(a, 'st_'+k) == getattr(b, 'st_'+k)
             for k in ('dev','ino','mode','nlink','size','mtime_ns','ctime_ns')),
         'input changed while hashing')
    need(expected is None or digest == expected, 'input digest differs: '+str(path))
    need(str(path) not in pins or pins[str(path)] == digest, 'conflicting input pin')
    pins[str(path)], sizes[str(path)] = digest, a.st_size
    return {'path': str(path), 'sha256': digest}


def strict(data):
    def pairs(rows):
        value = {}
        for k, v in rows:
            need(k not in value, 'duplicate JSON key'); value[k] = v
        return value
    def reject(value):
        raise ValueError('nonfinite JSON '+value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=reject)


def document(ref):
    pin(ref['path'], ref['sha256'])
    data = Path(ref['path']).read_bytes()
    need(hashlib.sha256(data).hexdigest() == ref['sha256'], 'selected JSON changed')
    return strict(data)


def merge(mapping):
    need(type(mapping) is dict, 'finite hash map')
    for p, h in mapping.items(): pin(p, h)


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False)+'\n').encode()


def write(path, data):
    with path.open('xb') as stream:
        stream.write(data); stream.flush(); os.fsync(stream.fileno())
    return {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest()}


def main():
    need(not os.path.lexists(B) and not os.path.lexists(OUT), 'exclusive future capture generation')
    refs = {}
    refs['concrete'] = pin(A/'concrete.json', 'a56bc1e33ea9f4b129a50c2bbecc35e500bb8c0f8821e573952e0b82a710ca77')
    concrete = document(refs['concrete']); binding = concrete['bindings']
    merge(concrete['expected_input_sha256'])
    refs['recipe'] = pin(C/'hol-remaining100-completed-audit-launch-recipe-v3.json', '629332842e186ddaf4fd8f42878548f6e8ee55b94a97df2273356722f646862b')
    recipe = document(refs['recipe'])
    for name, key in [('binder','template_binder'),('guard','guard'),('auditor','auditor')]:
        refs[name] = pin(**dict(path=recipe[key]['path'], expected=recipe[key]['sha256']))
    for name, key in [('activation','root_activation'),('recovery_certificate','root_recovery_certificate'),
                      ('guard_source_review','root_source_review'),('producer_result','producer_result'),('producer_ledger','producer_ledger')]:
        refs[name] = pin(binding[key]['path'], binding[key]['sha256'])
    certificate = document(refs['recovery_certificate'])
    refs['producer_plan'] = pin(certificate['producer_plan']['path'], certificate['producer_plan']['sha256'])
    refs['source_contract'] = pin(C/'remaining100-contract-v1.json', '87d4a7cbf637a23906d736ba707cf55305c0e8618833dd1b57b63eec0f8c1abf')
    refs['resource_helper'] = pin(C/'hol_remaining100_evidence_v3.py', 'b114c248e6b30c1b3f8c266684eee692cc1cc1e3e5493b8762dc1308329bd18a')
    refs['outer_launcher'] = pin(E/'hol-remaining100-completed-audit-outer-source-v2/launcher.py', 'ba1c9b98c24761f58095ef3352baa0c56aafd6ed4775ba6a7c811da2edefcdec')
    refs['outer_loader'] = pin(E/'hol-remaining100-completed-audit-outer-source-v2/outer-exact-buffer-loader.py', '38e5ddead97859c7c8b71c066e31a796307d248861032c13934fcb3ec30d83ae')
    refs['outer_source_review'] = pin(C/'hol-remaining100-completed-audit-outer-root-source-review-v2.json', '7e6c37e44cd24b0f09ecf90a094e3d99324f37722db94115a34a69d36455b07a')
    post_review = pin(C/'hol-remaining100-completed-audit-post-root-source-review-v2.json', '22e3ae90a22bad39fed519ddbbd9cb74e9ed4be1fb0c7ddc5a17ba97c53cea37')
    capture_review = pin(C/'hol-remaining100-completed-audit-post-capture-root-source-review-v2.json', 'cb0f30e5604b46650282973cabf6e6655f506d131fad351abdb28ef692385631')
    for ref in (refs['guard_source_review'], refs['outer_source_review'], post_review, capture_review):
        review = document(ref)
        need(review['source_review_passed'] is True and review['blocking_findings'] == [], 'root source clearance')
        merge(review['checked_files'])
        peer_ref = review['independent_source_review']; pin(peer_ref['path'], peer_ref['sha256'])
    metadata = document(certificate['root_metadata_observation']); merge(metadata['input_refs'])
    peer = document(certificate['independent_recovery_review']); merge(peer['checked_files'])
    need(len(binding['ordered_receipt_refs']) == 106, 'complete106 vector')
    for ref in binding['ordered_receipt_refs']:
        receipt = document(ref); parent = Path(ref['path']).parent
        need(set(receipt['evidence_files']) == {'request.json','admission.json','command.log','samples.jsonl','final-memory.json'}, 'original evidence set')
        for name, h in receipt['evidence_files'].items(): pin(parent/name, h)
    refs['linux_job_receipt'] = pin(ATTEMPT/'receipt.json', '4566c1a7c00407ffec8b12a099ab37c925625a57b2ec9601d825dbb24c3e9225')
    receipt = document(refs['linux_job_receipt'])
    need(receipt['exit_code'] == 0 and receipt['failure'] is None
         and receipt['inputs'] == concrete['expected_input_sha256'], 'new actual successful receipt')
    for name, h in receipt['evidence_files'].items():
        need(Path(name).name == name, 'local evidence filename'); pin(ATTEMPT/name, h)
    merge(receipt['outputs'])
    refs['auditor_admission'] = pin(Path(recipe['audit_directory'])/'admission.json', receipt['outputs'][recipe['audit_directory']+'/admission.json'])
    refs['auditor_report'] = pin(recipe['report'], '4607bd38d607967f75e2d2ce08fd72ed43c871d1fe4620f36ca19e8b763d7467')
    for key, name in [('outer_outcome','outer-outcome.json'),('launch_start','launch-start.json'),('runner_start','runner-start.json')]:
        refs[key] = pin(O/name)
    refs['tool_collection'] = pin(O/'tool-terminal-collection.json', '4214eafe5124f809fc8e9124c4ebc45b205064d0de40beb02fbd7c3ab7597b70')
    collection, outcome = document(refs['tool_collection']), document(refs['outer_outcome'])
    need(collection['session_id'] == 98727 and collection['direct_tool_terminal_collected'] is True
         and collection['tool_result']['exit_code'] == 0, 'actual collected terminal required')
    output = collection['start']['tool_result']['output'] + ''.join(row['tool_result']['output'] for row in collection['collections'])
    need(output == json.dumps(outcome, sort_keys=True, separators=(',',':'), allow_nan=False)+'\n', 'complete tool envelope differs')
    stream = outcome['runner_combined_output']; pin(stream['path'], stream['sha256'])
    need(base64.b64decode(stream['data'], validate=True) == Path(stream['path']).read_bytes(), 'complete raw transcript differs')
    helper = pin(S/'capture.py', '9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398')
    loader = pin(S/'exact-buffer-loader.py', '5dc300def1b99075e290edea71f1234244da1e1d5259e72943f9dcb53abb4bad')
    pin(E/'prepare-hol-post-capture-bindings-v1.py', '1f76d8eff6b323464905be160bd985aa7dc09342dfdcf9ada96f8bf124d33738')
    procedure_manifest = pin(E/'hol-completed-audit-actual-peer-procedure-source-v1/manifest.json', '32f8b62d5689fba7d27c22c318906f36af970bcb2522be25d76a5e6d7f0793c2')
    procedure = document(procedure_manifest)
    need(procedure['source_only'] is True and procedure['file_count'] == 15
         and procedure['execution_authorization'] is False and procedure['proof_acceptance'] is False
         and procedure['full_port_complete'] is False, 'fixed source-only actual-peer procedure')
    merge(procedure['checked_files'])
    pin(E/'hol-completed-audit-actual-peer-procedure-source-v1/freeze.json', 'a7bc091e65d53eb58c7c179db3c592627c818f77b6f90b2510b9750464e47ba5')
    pin(C/'hol-completed-audit-actual-peer-procedure-source-candidate-v1.json', '518d77211452a16b3a64323e42a333f0cbd89c2f848aa288a9c0cb7f322c9e83')
    pin(Path(__file__))
    refs['root_evidence_observation'] = None
    need(len(refs) == 24 and len(pins)+2 <= 4096, 'closed finite capture bounds')
    capsule = {'schema':'hol_remaining100_completed_audit_post_inputs_v1','refs':refs,
               'expected_outer_argv':shlex.split(collection['start']['arguments']['cmd'])}
    membership = {recipe['job_evidence']:[ATTEMPT.name], str(ATTEMPT):sorted([*receipt['evidence_files'],'receipt.json']),
                  recipe['audit_directory']:['admission.json','completed-audit.json']}
    plan = {'schema':'hol_completed_audit_post_capture_plan_v1','issuer':'root',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'capsule':capsule,
        'input_refs':pins,'source_review':post_review,'capture_directory':str(OUT),'expected_membership':membership,
        'scope':'finite_retained_completed_auditor_bytes_only_not_proof_or_compiler_admission',
        'proof_acceptance':False,'full_port_complete':False}
    data = encoded(plan); plan_ref = {'path':str(B/'capture-plan.json'),'sha256':hashlib.sha256(data).hexdigest()}
    review = {'schema':'hol_completed_audit_post_capture_plan_root_review_v1','issuer':'root',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'plan':plan_ref,
        'validator_source_review':post_review,'helper_source':helper,'loader_source':loader,
        'checked_files':{**pins,plan_ref['path']:plan_ref['sha256']},'source_review_passed':True,
        'blocking_findings':[],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    review_data = encoded(review)
    need(sum(sizes.values())+len(data)+len(review_data) <= 2**30, 'complete capture exceeds retained-byte cap')
    B.mkdir(); write(B/'capture-plan.json',data); review_ref = write(B/'root-capture-plan-review.json',review_data)
    print(json.dumps({'plan':plan_ref,'review':review_ref,'declared_files':len(pins),
                      'declared_bytes':sum(sizes.values()),'maximum_leaf_bytes':max(sizes.values()),
                      'actual_capture_or_proof_job_started':False,'full_port_complete':False}))


if __name__ == '__main__':
    main()
