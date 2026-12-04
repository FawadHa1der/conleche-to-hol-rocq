#!/usr/bin/env python3
"""Bounded source-only review; final complete-map freeze is deferred."""
import datetime
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
sys.dont_write_bytecode = True


def forbidden(*args, **kwargs):
    raise RuntimeError('source review forbids child processes and proof locks')


subprocess.Popen = forbidden
os.system = forbidden
fcntl.flock = forbidden
ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
checked = {}
resolved = {}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def pin(path, expected=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    target = path.resolve(strict=True)
    need(path.is_relative_to(ROOT) and target.is_relative_to(ROOT), 'outside repository source roots')
    got = sha(path)
    need(expected is None or got == expected, 'source hash mismatch: '+str(path))
    need(str(path) not in checked or checked[str(path)] == got, 'input changed during source review')
    checked[str(path)] = got
    resolved[str(path)] = str(target)
    return path


def unique(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, 'duplicate JSON key')
        out[key] = value
    return out


def read_json(path, expected=None):
    return json.loads(pin(path,expected).read_bytes(),object_pairs_hook=unique)


sources = {
    'SourceParallelRefinedMainQueueInvariant':('6d6276d4e75b17682c93feb6a74ebda50b91e59b7df2615a6432eaf5ed11ef22',327,21),
    'SourceParallelRefinedStopWorkerFrames':('c505614ec2efe7c975e80b8130f805a1bb3b77de5457d9b877b56973cf042ee9',177,16),
    'SourceParallelWorkerStopSuffix':('704418882aaf4373c9573e195776bc39ef378dfd156d7ad918c9ba9868252233',141,13),
    'SourceParallelWorkerStopSuffixInvariant':('34fe9b7f42221ff55f401c7b353eb4fadd80b07a2fdd0aeb24c3b3c387313648',366,26),
}
scanner = pin(ROOT/'verification/check_rocq_tokens.py')
spec = importlib.util.spec_from_file_location('stop_suffix_lexical_preflight',scanner)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
statements = {}
texts = {}
imports = {}
for name,(digest,line_count,proof_count) in sources.items():
    source = pin(ROOT/'rocq'/(name+'.v'),digest).read_text()
    texts[name] = source
    need(len(source.splitlines()) == line_count, 'source length mismatch')
    need(module.forbidden_tokens(source) == [], 'forbidden lexical token')
    need(len(re.findall(r'\bProof\.',source)) == len(re.findall(r'\bQed\.',source)) == proof_count, 'proof count mismatch')
    plain = re.sub(r'\(\*[\s\S]*?\*\)','',source)
    stack = []
    for char in plain:
        if char in '([': stack.append(char)
        elif char in ')]':
            need(bool(stack) and stack.pop() == {')':'(',']':'['}[char], 'delimiter mismatch')
    need(not stack, 'unclosed delimiter')
    need(not re.search(r'\b(?:admit|Axioms|Parameters|functional_extensionality)\b',plain), 'unexpected proof shortcut')
    statements[name] = []
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)',source):
        text = match.group()
        statements[name].append({'name':match.group(1),'line':source[:match.start()].count('\n')+1,
            'statement':text,'sha256':hashlib.sha256(text.encode()).hexdigest()})
    need(len(statements[name]) == proof_count, 'statement count mismatch')
    local = set()
    for block in re.findall(r'From ConLeche Require Import\s+([\s\S]*?)\.',plain):
        local.update(block.split())
    imports[name] = sorted(local)
    for dep in local:
        need(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',dep) is not None, 'unexpected direct import')
        pin(ROOT/'rocq'/(dep+'.v'))

# Verify exactly the two reviewed normalization lines, with unchanged
# statements and all non-proof bytes relative to the earlier unfrozen draft.
current = texts['SourceParallelWorkerStopSuffixInvariant']
earlier = current.replace(
    ' - unfold SS.MainStop,SS.ref;rewrite SS.view_lift;exact Main.',
    ' - unfold SS.MainStop;cbn[SS.lift SS.pc];unfold SS.ref;rewrite SS.view_lift;exact Main.').replace(
    ' - unfold SS.StopValue,SS.ref;rewrite SS.view_lift;split;assumption.',
    ' - unfold SS.StopValue;cbn[SS.lift SS.pc];unfold SS.ref;rewrite SS.view_lift;split;assumption.')
need(hashlib.sha256(earlier.encode()).hexdigest() == '1969cbc0b7b4c21ed3e2c79c59f4a9993d5ec68ad0f2a99b3695bfadcf4684ba',
     'reviewed draft delta differs')
strip_proofs = lambda text: re.sub(r'\bProof\.[\s\S]*?\bQed\.','Proof. Qed.',text)
need(strip_proofs(current) == strip_proofs(earlier), 'nonproof bytes changed')
parent_sha = '1a804b035f6f7bae37c91e5e9a49436b4d917ec27bc8707c6b2bdc9430fa57fb'
parent = read_json(C/'worker-stop-suffix-main-queue-parent-source-review-v1.json',parent_sha)
need(parent['source_scope_cleared'] is True and parent['source']['sha256'] == sources['SourceParallelRefinedMainQueueInvariant'][0],
     'independent helper review linkage differs')
for item in parent['inputs']:
    pin(item['path'],item['sha256'])
pin(C/'WORKER_REFINED_STOP_SUFFIX_DESIGN_V1.md','29ac1c3bc3daff93141ea8581a2d691949b64ad343513021b91d650110bfe844')
pin(C/'worker-refined-stop-suffix-independent-source-design-review-v1.json',
    '194be75ef02d44b006d5d05a5e89522846ac860f30f20fa8aafad3cded9defa5')
pin(C/'worker-refined-stop-suffix-root-source-design-review-v1.json',
    '11ccf8dd62a00c237b42c83c2f0703a2a1c1e5ad0455c5e8f6a73cfe3c2555b1')
pin(C/'worker-refined-notification-transport-independent-source-review-v1.json',
    '44fd4f9d2d6b38b785d3f1b083506bd720d64d0e837411b200c7424fdf62a3a7')
pin(Path(__file__))
for path,digest in checked.items():
    need(sha(path) == digest and str(Path(path).resolve(strict=True)) == resolved[path], 'input changed/alias retargeted')

receipt = {
    'schema':'worker_refined_stop_suffix_independent_source_review_v1',
    'reviewer':'/root/obligation_audit/queue_count_peer',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_scope_review_pass':True,'blocking_findings':[],
    'independence':'Reviewer authored only MainQueueInvariant21 proofs; parent independently reviewed it in1a804b03. Reviewer independently read in full all55 proofs of the other3 parent-authored modules. This record does not represent self-review as independent.',
    'independent_helper_review_sha256':parent_sha,
    'sources':{name:{'sha256':digest,'lines':lines,'proof_qed_pairs':proofs}
               for name,(digest,lines,proofs) in sources.items()},
    'source_statement_anchors':statements,'direct_source_imports':imports,
    'proof_source_findings':[
        'StopWorkerFrames preserves the exact nonzero pending-Get/Available classifier over all16 frozen rules, never treating main WaitingSwap true as Get. Worker main-thread frames use actual nonzero invoke/tick identity.',
        'Get tick event classification allows only Silent/Read and uses actual P.refinement for unchanged logical value. Swap bool/unit state types are explicit; blocked Silent derives missing cell and identical state; successful actual Swapped event derives true cell, real old reply and Good true.',
        'Suffix state contains one common runtime and authoritative table. lift copies actual R.Step output only in the worker constructor; immutable prefix/origins/drain and main absence are proved from concrete resource/other-actor lemmas.',
        'Exactly7 main primitive constructors plus one nonzero frozen-worker lift exist. Set/lock/acquire/unlock/notify control is literal; no completed call, arbitrary foreign callback, fake worker0, entry transition or cleanup constructor is added.',
        'Main queue fit always has Returned; actor0 Free/Acquiring/Held mode is preserved separately. Main request/acquire/unlock derive exact primitive conditions; release Allowed follows from acquired Protected, and acquire derives inactive/noTxn from physical validity.',
        'All8 preservation cases retain generalized MQ/SW fits and phase-sensitive StopValue. Main actual swap frames workers historical false replies without changing them to true. Worker Gets preserve logical Goodtrue while physical cell may be empty.',
        'Old G is recovered only with Free mode and old S only outside SetPending. NotifyAll uses both projections at the correct PC, invokes exact all-worker transport, retains main absence, and proves immediate pointwise wake effects/owner frame.',
        'entry_fit is pure fit construction from old invariants/Good/absence. initialized_entry_fit derives those from actual W prefix and R histories with original source-origin/Future machinery retained; neither theorem proves that real commit/catch/report reached stopWorkers.',
        'Reference history records actual H.Step observations. Extended runtime history requires Valid for the actual idle release guard and uses HE.Step for held entry; no whole old C.Step/W.Step recurrence is asserted.',
        'Two pre-freeze lift_valid tactic lines were normalized to retain the view_lift rewrite site. Exact prior-draft hash1969cbc0 reconstructed; all26 invariant-module statements and all nonproof bytes unchanged.',
    ],
    'limits':[
        'Next precedes actual optional promise cleanup/return; Site and resolveAll remain data, with real call-site consistency and main readiness obligations deferred to future entry proof.',
        'No liveness, eventual acquisition, no-lost-wake, future absence of sleepers, full worker recurrence, native synchronization identity or full-port correspondence accepted.',
        'All4 modules are uncompiled source proposals. Lexical/delimiter/source-signature checks do not establish ordinary elaboration or kernel validity.',
        'Complete source-map freeze/reconstruction explicitly deferred under root direction pending the separately preserved Main failure/repair. This review does not claim current whole1732/628 closure identity after that repair.',
    ],
    'total_new_statements':76,'independently_reviewed_parent_statements':55,
    'lexical_and_delimiter_checks_passed':True,
    'input_files_rehashed_before_and_after':len(checked),'input_sha256':checked,'resolved_input_paths':resolved,
    'final_complete_map_freeze_deferred':True,'new_source_map_generated':False,
    'compiler_executed':False,'coqdep_executed':False,'kernel_executed':False,'proof_lock_acquired':False,
    'actual_Main_or_execution_artifacts_accessed':False,'old_source_or_evidence_modified':False,
    'ready':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
out = C/'worker-refined-stop-suffix-independent-source-review-v1.json'
with out.open('x') as stream:
    json.dump(receipt,stream,indent=2,sort_keys=True)
    stream.write('\n')
out.chmod(0o444)
Path(__file__).chmod(0o444)
print(json.dumps({'receipt':str(out),'sha256':sha(out),'inputs':len(checked),'statements':76},indent=2))
