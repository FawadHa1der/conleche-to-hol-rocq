#!/usr/bin/env python3
"""Incremental Linux compilation into a fresh directory, with optional coqchk.

Successful compiler receipts justify object reuse, not proof acceptance or an
accepted partial certificate. Compile-only mode is explicitly diagnostic.
"""
import argparse
import gc
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import traceback

import rocq_fresh_v2 as fresh
from linux_job import GIB, exclusive_json, sha

CLOUD = Path(__file__).resolve().parent
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
HELPERS = {str(CLOUD / name): sha(CLOUD / name) for name in
           ('rocq_incremental.py', 'rocq_fresh_v2.py', 'rocq_dependencies.py', 'linux_job.py', 'rocq_timeout.py')}
import rocq_timeout
VERDICT_TARGETS = frozenset({
    'AguaLELFVerdict', 'AguaLInstallationCount', 'AguaLPendingDecodedCalls',
    'AguaLPendingAppendCall', 'AguaLPendingLoaded', 'AguaLEnvInstallValue', 'AguaLPendingPromoted',
})
RETURN_TARGETS = (VERDICT_TARGETS - {'AguaLELFVerdict'}) | {
    'AguaLELFRequestImage', 'AguaLELFRequestAssumptions', 'AguaLELFMainReturn', 'AguaLELFReturnTrace',
}
# All 2,062 hashes and direct imports of the linked return-trace-v1 build.
RETURN_CLOSURE_SHA256 = '9cb0f0871af9890083c0652f52ddeb5635bd7640df4fe5a5005b988ae0f0de79'
# Joint recursive audit of the linked queue, pending guards and map return.
# Bind the complete source graph and the exact checker argument order.
LINKED_TARGETS = (
    'X64MainLoopRun', 'AguaLELFMainArgv', 'AguaLELFMainSetupWitness',
    'AguaLELFRequestImage', 'AguaLInstallationCount', 'AguaLPendingDecodedCalls',
    'AguaLPendingAppendCall', 'AguaLPendingLoaded', 'AguaLEnvInstallValue',
    'AguaLPendingPromoted', 'AguaLELFRequestAssumptions', 'AguaLELFMainReturn',
    'AguaLELFReturnTrace', 'AguaLPendingLoss', 'AguaLELFTailABI',
    'X64MainArgvReturn', 'AguaLPendingPromotionBounds', 'AguaLPendingPhysicalBounds',
    'AguaLPendingPinGuard', 'AguaLPendingPinRom', 'AguaLPendingAppending',
    'AguaLPendingDeclSafe', 'AguaLPendingTwoCalls', 'AguaLPendingRuleRoom',
    'AguaLELFMainCompare', 'X64MainStrtolReturn', 'AguaLPendingIndResidual',
    'AguaLPendingBlockRules', 'AguaLPendingBlockCopy', 'AguaLPendingPrepared',
    'AguaLPendingLinked', 'X64MainFstat', 'AguaLPendingSyntax',
    'X64MainOpenReturn', 'AguaLPendingRichQueue', 'AguaLPendingValueCalls',
    'AguaLPendingWorker', 'AguaLELFQueuedRows', 'AguaLELFOutputRows',
    'AguaLPendingReady', 'AguaLPendingVisits', 'AguaLPendingCoreCalls',
    'AguaLPendingReadbackGrowth', 'AguaLPendingGuardReachable', 'AguaLPendingGuardWrites',
    'AguaLPendingGuardGraphs', 'AguaLPendingGuardIntegration', 'X64MainMapReturn',
)
LINKED_CLOSURE_SHA256 = 'fe2b3844564753325005a8ecaa8cb01122a3495c4359dc096ee04763e529368e'
# Bind the ordered worker targets and the previously audited linked selection.
ORDERED_TARGETS = (
    'AguaLELFOrderedCheck', 'AguaLELFWorkerStamps', 'AguaLELFWorkerCheck',
    'AguaLELFInstalledQueue', 'X64MainGrowWitness', 'X64MainRegionChain',
    'X64MainReadChain', 'AguaLPendingSourceStep', 'AguaLPendingBlockPairing',
) + LINKED_TARGETS
ORDERED_CLOSURE_SHA256 = '5329a6d0e3c0ae30fc7aa765de09955ccd76eed5735e6f454e99001b621e5757'
# Recursive audit of the open-scratch migration, pin sites and buffered trace.
COMBINED_TARGETS = ORDERED_TARGETS + (
    'AguaLPendingWorkerReturn', 'AguaLPendingGraphAssumptions', 'AguaLPendingPinNamesLevels',
    'AguaLPendingGraphFold', 'AguaLPendingGraphCompact', 'AguaLPendingIwAssumptions',
    'AguaLELFBufferedAssumptions', 'AguaLELFBufferedOutput', 'AguaLPendingSliceOwners',
    'AguaLELFOpenCheck', 'AguaLELFBufferedSource',
    'AguaLPendingPinSeven', 'AguaLPendingSliceDirect', 'AguaLELFBufferedTrace',
)
COMBINED_CLOSURE_SHA256 = 'cedfc95147fb28dbe9cce7aab535dcdc8661e42bd16b9f8c44781eb430d071ec'
# Add the independent concrete return trace and the three pin/boot targets.
BOOT_TARGETS = COMBINED_TARGETS + (
    'AguaLELFConcreteTrace', 'AguaLELFChildSource', 'AguaLELFBootTrace', 'AguaLPendingSliceSingle',
)
BOOT_CLOSURE_SHA256 = '49ac83f744f57f386beb189cafedb8a9a2d5f1276dcc390cdad2d7dfd5729731'
# Retain the complete recursive boot selection and add all live-row reports.
ROWS_TARGETS = BOOT_TARGETS + (
    'AguaLELFBootReport', 'AguaLELFCliOutput', 'AguaLPendingFailedSite',
    'AguaLPendingWorkerLeafEffects', 'AguaLPendingSliceReports', 'AguaLPendingFoldReports',
    'AguaLPendingCallReports', 'AguaLPendingGuardReports', 'AguaLELFReportAssumptions',
    'AguaLPendingPushReports', 'AguaLPendingPoolReports', 'AguaLPendingPromoteReports',
)
ROWS_CLOSURE_SHA256 = '912c13c07847bea266590bde17787e189e9734dc97e268d6d589ab64fc5a4f05'
# Retain the recursive rows selection and add the seven ordered effects roots.
EFFECTS_TARGETS = ROWS_TARGETS + (
    'X64DriverAnonymousReturn', 'AguaLPendingAndConflicts', 'AguaLPendingOrderedEffects',
    'X64DriverRomChild', 'AguaLPendingOrderedChildren', 'AguaLPendingMissEffects',
    'AguaLPendingMissOrdered',
)
EFFECTS_CLOSURE_SHA256 = '0828395e19c98d0a9b72b95849a4eac8c7361398f61e1ccbd9bb668583030851'
# The first seven worker and reader roots already end the effects roster.
WORKER_READER_TARGETS = EFFECTS_TARGETS + (
    'X64DriverRomParent', 'AguaLPendingExprOrdered', 'AguaLPendingChildOrdered',
    'AguaLPendingChildArrayOrdered', 'X64DriverRomWord', 'AguaLPendingKeyOrdered',
    'AguaLPendingNameHeaders', 'AguaLPendingMemoSortFlow', 'X64DriverRomSpan',
    'AguaLPendingMemoSortValues', 'AguaLPendingJointOrdered', 'AguaLPendingParamOrdered',
    'AguaLPendingParamJoint', 'X64DriverRomScan',
)
WORKER_READER_CLOSURE_SHA256 = 'c007df1180127428d23e4baade12816a0639809d2f710a9015404b336dace7d2'


# Recheck all earlier roots alongside worker memo preservation and the
# first mapped call to string interning, including their shared imports.
WORKER_COPY_TARGETS = WORKER_READER_TARGETS + (
    'AguaLPendingTempMemoOrdered', 'X64DriverRomStringCall',
)
WORKER_COPY_CLOSURE_SHA256 = 'f13df02e20b6975f300bc845d98ae6d5717043d6b27b0e4a3d3930c5525e34cf'


# Roll the two later results into the same recursive run. Retain the full
# earlier target order even though the slice proof depends on the memo proof.
WORKER_CALL_TARGETS = WORKER_COPY_TARGETS + (
    'AguaLPendingTempSliceOrdered', 'X64NumericInternalCall',
)
WORKER_CALL_CLOSURE_SHA256 = '9091045369e4ab05dd58a29d9c9b8346e03a87bbb1108e6b19213d4be6b2d3ce'


# Keep the complete prior audit and both extensions, including their report roots.
WORKER_EQ_TARGETS = WORKER_CALL_TARGETS + (
    'AguaLPendingTempListEntry',
    'X64NstrGuardResult',
    'X64DriverRomEqSlots',
    'AguaLPendingTempListHandoff',
    'AguaLPendingTempListTyped',
    'AguaLPendingTempListAfterRemaining',
    'AguaLPendingTempListAfterStoreCases',
    'AguaLPendingTempListAfterRom',
    'AguaLPendingTempListAfterReserved',
    'AguaLPendingTempListAfterLevelGet',
    'AguaLPendingTempListAfterParsed',
    'AguaLPendingTempListAfterDivision',
    'AguaLPendingTempListAfterPiJoin',
    'AguaLPendingTempListPiLeaves',
    'AguaLPendingTempListAfterFrontierStores',
    'AguaLPendingTempListAfterPublished',
    'AguaLPendingTempListPiRows',
    'AguaLPendingTempListPiResolved',
    'AguaLPendingTempListPiGeometry',
    'AguaLPendingTempListScratchFresh',
    'AguaLPendingTempListScratchRows',
    'AguaLPendingTempListScratchResolved',
    'AguaLPendingMemoStartResolved',
    'AguaLPendingParamStartResolved',
    'AguaLPendingParamNamesResolved',
    'AguaLPendingRuleStartResolved',
    'AguaLWorkerRulesAssumptions',
    'AguaLPendingRuleHistories',
    'X64DriverRomVector',
    'X64DriverRomNamesLoop',
    'X64DriverRomPair',
    'X64RomPairAssumptions',
    'X64DriverInitialReader',
    'X64InitialReaderAssumptions',
    'X64DriverRomLs',
    'X64DriverReservedCalls',
    'X64DriverReservedReturn',
    'X64DriverFrontPair',
    'X64DriverCheckASlots',
    'X64DriverFrontReturned',
    'X64DriverAllPins',
    'X64DriverInstallFold',
    'X64InstallFoldSource',
    'X64FrontAuditAssumptions',
    'X64DriverCheckAComplete',
    'X64CheckAReturnAssumptions',
    'X64DriverCheckAMapped',
    'X64DriverCheckAComparison',
    'X64CheckAAgreementAssumptions',
    'X64DriverCheckAHead',
    'X64AlignedHeadAssumptions',
    'X64DriverCheckAEnter',
    'X64AlignedStoreAssumptions',
    'X64DriverNumericCheckA',
    'X64AlignedCheckAAssumptions',
)
WORKER_EQ_CLOSURE_SHA256 = '1efca399b94483daeaa63bf53f56881586280268f753c6d3ff07f162b810ddff'

WORKER_PRESIZE_TARGETS = (
    WORKER_EQ_TARGETS[:WORKER_EQ_TARGETS.index('AguaLPendingRuleHistories') + 1]
    + ('AguaLPendingRuleRecursor',)
    + WORKER_EQ_TARGETS[WORKER_EQ_TARGETS.index('AguaLPendingRuleHistories') + 1:]
    + (
        'X64DriverNumericCapacity',
        'X64AlignedCapacityAssumptions',
        'AguaLPendingRuleCopies',
        'AguaLPendingRuleBanks',
        'X64DriverNumericPins',
        'X64AlignedPinsAssumptions',
        'AguaLPendingRulePointers',
        'AguaLPendingRuleNested',
        'AguaLPendingRuleSum',
        'AguaLPendingRuleStored',
        'X64DriverNumericPresize',
        'X64AlignedPresizeAssumptions',
    )
)
WORKER_PRESIZE_CLOSURE_SHA256 = '907fd9f019da539aff299bffa064601d4f0a00437e74d1fb009348867dd5fc01'

WORKER_FIRST_MISS_TARGETS = WORKER_PRESIZE_TARGETS + (
    'AguaLPendingRuleDeclKeep',
    'AguaLPendingRuleHeaders',
    'AguaLPendingRulePublish',
    'AguaLPendingRuleBasis',
    'AguaLPendingRuleBasisRom',
    'AguaLPendingRuleRomSpan',
    'AguaLPendingRuleRomCi',
    'AguaLPendingRuleRomRow',
    'AguaLPendingRuleRomResolved',
    'X64DriverNumericOrdered',
    'X64ReplyMapped',
    'X64DriverNumericAligned',
    'X64DriverNumericReturn',
    'X64ReaderMapped',
    'X64AlignedReaderReplyAssumptions',
)
WORKER_FIRST_MISS_CLOSURE_SHA256 = 'f311726ec420443893f1c4b591eee36b11b4f5db725fd2dc3fdd5bc1ca66c8e6'


def joint_profiles():
    # These audits all pin an ordered target list and its entire dependency graph.
    return {
        'agua-linked': ('linked', LINKED_TARGETS, LINKED_CLOSURE_SHA256),
        'agua-ordered': ('ordered', ORDERED_TARGETS, ORDERED_CLOSURE_SHA256),
        'agua-open-combined': ('combined', COMBINED_TARGETS, COMBINED_CLOSURE_SHA256),
        'agua-boot': ('boot', BOOT_TARGETS, BOOT_CLOSURE_SHA256),
        'agua-rows': ('rows', ROWS_TARGETS, ROWS_CLOSURE_SHA256),
        'agua-effects': ('effects', EFFECTS_TARGETS, EFFECTS_CLOSURE_SHA256),
        'agua-worker-reader': ('worker-reader', WORKER_READER_TARGETS, WORKER_READER_CLOSURE_SHA256),
        'agua-worker-copy': ('worker-copy', WORKER_COPY_TARGETS, WORKER_COPY_CLOSURE_SHA256),
        'agua-worker-call': ('worker-call', WORKER_CALL_TARGETS, WORKER_CALL_CLOSURE_SHA256),
        'agua-worker-eq': ('worker-eq', WORKER_EQ_TARGETS, WORKER_EQ_CLOSURE_SHA256),
        'agua-worker-presize': ('worker-presize', WORKER_PRESIZE_TARGETS, WORKER_PRESIZE_CLOSURE_SHA256),
        'agua-worker-first-miss': ('worker-first-miss', WORKER_FIRST_MISS_TARGETS, WORKER_FIRST_MISS_CLOSURE_SHA256),
    }


TRACED_PROFILES = ('agua-verdict', 'agua-return', *joint_profiles())
# The 1,333 source hashes and direct import lists rooted at AguaLELFChecker in
# evidence/agua-loaded-elf-driver-v7/plan.json. This binds the costly subgraph
# independently of any changes to the source-level verdict proofs above it.
ELF_CLOSURE_SHA256 = '595a99b638e508896f71376ae73ddbab9b122dda9d67070fa86ce39abc2fd100'


def need(value, message):
    if not value:
        raise RuntimeError(message)


def runtime_paths(prefix):
    return {'ROCQLIB': str(prefix / 'lib/coq'), 'COQLIB': str(prefix / 'lib/coq'),
            'ROCQRUNTIMELIB': str(prefix / 'lib/rocq-runtime'), 'OCAMLLIB': str(prefix / 'lib/ocaml'),
            'OCAMLPATH': str(prefix / 'lib'), 'CAML_LD_LIBRARY_PATH': str(prefix / 'lib/stublibs')}


def compiler_command(coqc, name, identity):
    # Old builds have no timing field. Bind the only extra flag to the
    # original build, even when reusing its object for a later kernel run.
    timed = identity.get('compiler_timing', False)
    need(type(timed) is bool and (not timed or (
        identity.get('compile_only') is True and identity.get('keep_going') is True)),
        'unexpected compiler timing mode')
    return [str(coqc), '-q', *(['-time'] if timed else []), '-R', '.', 'ConLeche', name + '.v']


def policies(profile, name=None, digest=None):
    if name is not None:
        return fresh.runner_policy(300, 12 * GIB) if profile == 'main' else fresh.compile_policy(name, digest)
    if profile == 'agua-elf':
        return fresh.runner_policy(10800, 8 * GIB)
    if profile in joint_profiles():
        return fresh.runner_policy(21600, 14 * GIB)
    if profile in TRACED_PROFILES:
        return fresh.runner_policy(14400, 10 * GIB)
    return fresh.runner_policy(3600, (16 if profile == 'main' else 4) * GIB)


def compile_policy(identity, name, digest):
    policy = policies(identity['profile'], name, digest)
    if 'trial_seconds' in identity:
        seconds = identity['trial_seconds']
        need(type(seconds) is int and seconds == 45 and identity['compile_only'] is True
             and identity['keep_going'] is True and identity['compiler_timing'] is True,
             'invalid short trial mode')
        policy = dict(policy, timeout_seconds=min(seconds, policy['timeout_seconds']))
    return policy


def resource_contract(profile):
    kernel = policies(profile)
    compiler = fresh.runner_policy(300, 12 * GIB) if profile == 'main' else fresh.resource_contract()
    if profile == 'agua-elf' or profile in TRACED_PROFILES:
        # The inherited compiler description also records the audit limits.
        # Update the build-local copy so it agrees with the kernel receipt.
        compiler['schema'] = 'rocq_incremental_' + profile.replace('-', '_') + '_profile_v1'
        compiler['fixed_arguments'].update(audit_seconds=kernel['timeout_seconds'],
                                           audit_rss_gib=kernel['rss_cap_bytes'] // GIB)
        compiler['recursive_kernel_policy'] = kernel
    return {'compile': compiler, 'kernel': kernel}


def closure(entries, targets):
    reachable = set()
    todo = list(targets)
    while todo:
        name = todo.pop()
        if name not in reachable:
            reachable.add(name)
            todo.extend(entries[name]['imports'])
    return reachable


def validate_plan(plan, pins):
    order, entries, targets = plan['order'], plan['modules'], plan['targets']
    need(order and len(order) == len(set(order)) and set(order) == set(entries), 'invalid module set')
    need(targets and len(targets) == len(set(targets)) and set(targets) <= set(order), 'invalid targets')
    need(pins == {name: entries[name]['sha256'] for name in order}, 'exact complete source pins required')
    if 'module_count' in plan:
        need(type(plan['module_count']) is int and plan['module_count'] == len(order), 'incorrect module_count')
    seen = set()
    for name in order:
        entry = entries[name]
        need(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name) and
             re.fullmatch(r'[0-9a-f]{64}', entry['sha256']), 'invalid module/digest')
        need(len(entry['imports']) == len(set(entry['imports'])) and set(entry['imports']) <= seen,
             'non-topological or duplicate imports: ' + name)
        seen.add(name)
    need(closure(entries, targets) == set(order), 'modules outside recursive target closure')
    return order, entries, targets


def closure_digest(entries, targets):
    rows = {name: [entries[name]['sha256'], entries[name]['imports']]
            for name in closure(entries, targets)}
    return hashlib.sha256(json.dumps(rows, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def elf_closure_digest(entries):
    return closure_digest(entries, ['AguaLELFChecker'])


def validate_profile(profile, entries, targets):
    joint = joint_profiles()
    if profile == 'agua-elf':
        need(targets == ['AguaLELFChecker'], 'agua-elf requires AguaLELFChecker as the sole target')
    elif profile in joint:
        label, roots, digest = joint[profile]
        need(tuple(targets) == roots, f'{profile} requires the reviewed {label} targets in order')
        need(closure_digest(entries, targets) == digest, f'reviewed {label} dependency closure changed')
    elif profile == 'agua-return':
        need(set(targets) == RETURN_TARGETS, 'agua-return requires the ten return targets')
        need(closure_digest(entries, targets) == RETURN_CLOSURE_SHA256,
             'reviewed return dependency closure changed')
    elif profile == 'agua-verdict':
        need(set(targets) == VERDICT_TARGETS, 'agua-verdict requires the seven verdict targets')
        need('AguaLELFChecker' in closure(entries, ['AguaLELFVerdict']),
             'AguaLELFVerdict must require AguaLELFChecker')
        need(elf_closure_digest(entries) == ELF_CLOSURE_SHA256, 'reviewed ELF dependency closure changed')


def _direct_origin_path(raw):
    """Confirm an unchanged absolute spelling with one Linux path walk.

    No prefix cache. Even a previously checked parent may have become a
    symlink. Only trust an exact match, never substitute a descriptor's
    target for a receipt path. Aliases and unavailable procfs go through
    the original strict resolver. Content hashes are checked separately.
    """
    if not hasattr(os, 'O_PATH') or raw.endswith(' (deleted)'):
        return False
    try:
        fd = os.open(raw, os.O_PATH)
        try:
            return os.readlink(f'/proc/self/fd/{fd}') == raw
        finally:
            os.close(fd)
    except OSError:
        return False


class Origins:
    """Read only exact compiler lineage; do not replay historical audit graphs."""
    def __init__(self, directories, tool_hashes, library_hashes, runtime):
        self.directories = [Path(p).resolve(strict=True) for p in directories]
        self.tools, self.libraries, self.runtime = tool_hashes, library_hashes, runtime
        self.hashes, self.documents, self.contexts, self.verified = {}, {}, {}, {}
        self._resolved = {}
        self.runner_sha = HELPERS[str(CLOUD / 'linux_job.py')]
        for directory in self.directories:
            self.context(directory)

    def _canonical(self, path):
        # Receipt paths recur for every direct import and compiler control.
        # Keep the original spelling (including ..) to check for redirection
        # at each recheck. This cache lives for just one Origins instance.
        raw = os.fspath(path)
        if not os.path.isabs(raw):
            raw = os.path.join(os.getcwd(), raw)
        if raw not in self._resolved:
            self._resolved[raw] = Path(raw) if _direct_origin_path(raw) else Path(raw).resolve(strict=True)
        return self._resolved[raw]

    def hash(self, path, expected=None):
        path = self._canonical(path)
        if path not in self.hashes:
            self.hashes[path] = sha(path)
        actual = self.hashes[path]
        if expected is not None and actual != expected:
            raise RuntimeError('changed origin input: ' + str(path))
        return actual

    def doc(self, path, expected=None):
        canonical = self._canonical(path)
        digest = self.hash(path, expected)
        if canonical not in self.documents:
            data = canonical.read_bytes()
            need(hashlib.sha256(data).hexdigest() == digest, 'origin metadata changed while reading')
            self.documents[canonical] = json.loads(data)
        return self.documents[canonical]

    def context(self, directory):
        directory = self._canonical(directory)
        if directory not in self.contexts:
            identity = self.doc(directory / 'identity.json')
            need(identity['tool_sha256'] == self.tools and identity['library_sha256'] == self.libraries
                 and identity['runtime'] == self.runtime, 'origin toolchain/runtime differs: ' + str(directory))
            plan = self.doc(directory / 'source-plan.json', identity['plan_sha256'])
            self.contexts[directory] = (identity, plan)
        return self.contexts[directory]

    def compiler_receipt(self, name, entry, object_sha, reference):
        """Validate the original coqc command and its actual direct proof inputs."""
        receipt = self.doc(reference['receipt'], reference['receipt_sha256'])
        cwd = self._canonical(receipt['cwd'])
        identity, plan = self.context(cwd)
        original = plan['modules'][name]
        need(original['sha256'] == entry['sha256'] and original['imports'] == entry['imports'],
             'original compiler source/imports differ: ' + name)
        coqc = Path(self.runtime['OCAMLPATH']).parent / 'bin/coqc'
        source, obj = cwd / (name + '.v'), cwd / (name + '.vo')
        need(receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0
             and receipt['failure'] is None and receipt['runner_sha256'] == self.runner_sha,
             'original compiler did not succeed under the Linux runner')
        need(receipt['command'] == compiler_command(coqc, name, identity) and
             receipt['executable'] == {'path': str(coqc.resolve()), 'sha256': self.tools['coqc']},
             'original compiler command/tool differs')
        need(receipt['expected_outputs'] == [str(obj)] and receipt['outputs'] == {str(obj): object_sha},
             'original compiler output differs')
        need(receipt['inputs'].get(str(source)) == entry['sha256'], 'original compiler source pin absent')
        if 'trial_seconds' in identity:
            fresh.verify_policy(receipt, compile_policy(identity, name, entry['sha256']))
        if 'compiler_timing' in identity:
            # New builds pin the command mode in a build-local identity.
            # A receipt must include the complete set of immutable controls.
            controls = {str(cwd / 'identity.json'): self.hash(cwd / 'identity.json'),
                        str(cwd / 'source-plan.json'): identity['plan_sha256'],
                        str(cwd / 'source-pins.json'): identity['source_pins_sha256'],
                        **identity['helper_snapshots']}
            need(all(receipt['inputs'].get(path) == digest for path, digest in controls.items()),
                 'original compiler controls absent or changed')
        # Join once per predecessor. The exact same key must be present
        # in the receipt and supply the object hash to the caller.
        dependencies = {dep: str(cwd / (dep + '.vo')) for dep in entry['imports']}
        need({p for p in receipt['inputs'] if p.endswith('.vo')} == set(dependencies.values()),
             'original compiler dependency object set differs')
        need(all(receipt[k] is False for k in FLAGS), 'compiler receipt claims acceptance')
        for path, digest in receipt['inputs'].items():
            self.hash(path, digest)
        self.hash(source, entry['sha256']); self.hash(obj, object_sha)
        for filename, digest in receipt['evidence_files'].items():
            need(Path(filename).name == filename, 'non-local receipt evidence')
            self.hash(Path(reference['receipt']).parent / filename, digest)
        return {dep: receipt['inputs'][path] for dep, path in dependencies.items()}

    def module(self, directory, name):
        key = (directory, name)
        if key in self.verified:
            return self.verified[key]
        _, plan = self.context(directory)
        entry = plan['modules'][name]
        marker_path = directory / 'compiled' / (name + '.json')
        if not marker_path.is_file():
            return None  # Failed/unattempted outputs have no successful marker.
        marker = self.doc(marker_path)
        need(marker['source_sha256'] == entry['sha256'], 'origin marker/source mismatch')
        source, obj = directory / (name + '.v'), directory / (name + '.vo')
        self.hash(source, entry['sha256']); self.hash(obj, marker['object_sha256'])
        if 'receipt' in marker:
            reference = {k: marker[k] for k in ('receipt', 'receipt_sha256')}
        elif 'original_compile_receipt' in marker:
            reference = marker['original_compile_receipt']
        else:
            need(marker.get('kind') == 'reused_partial_certificate', 'unsupported origin copy marker')
            copied = self.doc(marker['copy_receipt'], marker['copy_receipt_sha256'])
            need(copied['destination'] == str(obj) and copied['destination_sha256'] == marker['object_sha256']
                 and copied['module_source_sha256'] == entry['sha256'], 'partial copy destination differs')
            reference = copied['original_compile_receipt']
            original_marker = self.doc(copied['original_compile_marker']['path'], copied['original_compile_marker']['sha256'])
            need(all(original_marker[k] == reference[k] for k in reference), 'original copy receipt join differs')
        dependencies = self.compiler_receipt(name, entry, marker['object_sha256'], reference)
        for dep, digest in dependencies.items():
            self.hash(directory / (dep + '.vo'), digest)
        if 'dependencies' in marker:
            need(set(marker['dependencies']) == set(dependencies) and all(
                marker['dependencies'][dep]['object_sha256'] == digest for dep, digest in dependencies.items()),
                'origin marker dependency objects differ')
        result = {'source_sha256': entry['sha256'], 'imports': entry['imports'],
                  'object': str(obj), 'object_sha256': marker['object_sha256'], 'dependencies': dependencies,
                  'origin_marker': {'path': str(marker_path), 'sha256': self.hash(marker_path)},
                  'original_compile_receipt': reference}
        self.verified[key] = result
        return result

    def select(self, name, entry, dependency_objects):
        for directory in self.directories:
            _, plan = self.context(directory)
            old = plan['modules'].get(name)
            if old is None or old['sha256'] != entry['sha256'] or old['imports'] != entry['imports']:
                continue
            candidate = self.module(directory, name)
            if candidate and candidate['dependencies'] == dependency_objects:
                return candidate
        return None

    def recheck(self):
        for raw, canonical in self._resolved.items():
            if raw == str(canonical) and _direct_origin_path(raw):
                continue
            if os.path.realpath(raw, strict=True) != str(canonical):
                raise RuntimeError('origin path changed during use: ' + raw)
        for path, digest in self.hashes.items():
            need(sha(path) == digest, 'origin changed during use: ' + str(path))

    def release_for_kernel(self):
        """Discard parsed staging records after selection and preflight.

        Both the canonical paths and every original spelling remain pinned.
        The post-kernel recheck resolves them again and reads every file.
        """
        self.documents.clear()
        self.contexts.clear()
        self.verified.clear()
        gc.collect()
        if hasattr(os, 'posix_fadvise') and hasattr(os, 'POSIX_FADV_DONTNEED'):
            for path in self.hashes:
                if path.is_relative_to('/workspace/.proof-native'):
                    _advise_origin(path)


def _advise_origin(path):
    """Best-effort read-cache hint on completed inputs, outside proof commands."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        try:
            info = os.fstat(fd)
            if (stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid()
                    and os.readlink(f'/proc/self/fd/{fd}') == str(path)):
                os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
        finally:
            os.close(fd)
    except OSError:
        # Only the hint is optional. Neither content check uses this handler.
        return


def inspect_origins(origins):
    rows = []
    for directory in origins.directories:
        _, plan = origins.context(directory)
        verified = copied = 0
        for name in plan['order']:
            candidate = origins.module(directory, name)
            if candidate:
                verified += 1
                copied += Path(candidate['original_compile_receipt']['receipt']).parents[2] != directory
        rows.append({'origin': str(directory), 'plan_modules': len(plan['order']),
                     'verified_successful_compiles': verified, 'copied_original_compiles': copied,
                     'missing_success_markers': len(plan['order']) - verified})
    origins.recheck()
    return {'origins': rows, 'hashed_files': len(origins.hashes), 'proof_job_run': False, **FLAGS}


class CompilerDiagnostic(Exception):
    """A recorded source error or supervised timeout with no object."""


def verify_diagnostic(attempt, receipt, command, build, inputs, obj, tool_hash):
    """The runner skips its normal output and input checks on nonzero exit."""
    saved = attempt / 'receipt.json'
    need(not saved.is_symlink() and json.loads(saved.read_bytes()) == receipt, 'failed compiler receipt changed')
    timed_out = rocq_timeout.is_timeout(receipt)
    if timed_out:
        need(set(receipt['evidence_files']) == rocq_timeout.EVIDENCE, 'incomplete timeout evidence')
    need((timed_out or (receipt['status'] == 'command_failed' and receipt['exit_code'] == 1
                        and receipt['failure'] == 'RuntimeError: nonzero command exit'))
         and receipt['command'] == command and receipt['cwd'] == str(build)
         and receipt['runner_sha256'] == HELPERS[str(CLOUD / 'linux_job.py')]
         and all(receipt[k] is False for k in FLAGS), 'unexpected compiler failure')
    tool = Path(command[0]).resolve(strict=True)
    need(receipt['executable'] == {'path': str(tool), 'sha256': tool_hash}
         and sha(tool) == tool_hash and receipt['inputs'] == {str(p.resolve()): sha(p) for p in inputs},
         'failed compiler inputs or executable changed')
    marker = build / 'compiled' / (obj.stem + '.json')
    need(receipt['expected_outputs'] == [str(obj)] and not receipt.get('outputs')
         and all(not p.exists() and not p.is_symlink() for p in (obj, marker)),
         'unexpected output from failed compile')
    for name, digest in receipt['evidence_files'].items():
        path = attempt / name
        need(Path(name).name == name and path.is_file() and not path.is_symlink()
             and sha(path) == digest, 'compiler diagnostic changed')
    if timed_out:
        try:
            with (attempt / 'samples.jsonl').open('rb') as samples:
                rocq_timeout.verify_timeout(receipt, json.loads((attempt / 'request.json').read_bytes()),
                                            json.loads((attempt / 'admission.json').read_bytes()),
                                            map(json.loads, samples))
        except (ValueError, KeyError, TypeError, OSError, OverflowError) as error:
            raise RuntimeError('invalid compiler timeout evidence: ' + str(error)) from error
        return
    log = (attempt / 'command.log').read_bytes()
    need('command.log' in receipt['evidence_files'] and
         re.search(rb'^File "(?:\./)?' + re.escape(command[-1].encode()) + rb'", line \d+', log, re.M)
         and re.search(rb'^Error:', log, re.M), 'missing source diagnostic')


def run_build(args, tools, tool_hashes, library_hashes, runtime, origins):
    keep_going = args.keep_going
    need(not keep_going or args.compile_only, '--keep-going requires --compile-only')
    short = getattr(args, 'short_trials', False)
    need(not short or (keep_going and args.compile_only), '--short-trials requires --compile-only --keep-going')
    plan_path, pins_path = args.plan.resolve(strict=True), args.source_pins.resolve(strict=True)
    plan_bytes, pins_bytes = plan_path.read_bytes(), pins_path.read_bytes()
    parsed_hashes = {str(plan_path): hashlib.sha256(plan_bytes).hexdigest(),
                     str(pins_path): hashlib.sha256(pins_bytes).hexdigest()}
    plan, pins = json.loads(plan_bytes), json.loads(pins_bytes)
    order, entries, targets = validate_plan(plan, pins)
    validate_profile(args.profile, entries, targets)
    allowed = [fresh.ROOT.resolve(), *[p.resolve(strict=True) for p in args.source_root]]
    sources = {name: (fresh.ROOT / entries[name]['path']).resolve(strict=True) for name in order}
    for name, source in sources.items():
        need(any(source.is_relative_to(root) for root in allowed), 'source outside allowed roots')
        need(sha(source) == pins[name], 'selected source changed: ' + name)
    build = args.build.resolve()
    need(all(not build.is_relative_to(p) and not p.is_relative_to(build)
             for p in [args.prefix.resolve(), *origins.directories]), 'build overlaps toolchain/origin')
    build.mkdir(parents=True, exist_ok=False)
    (build / 'compiled').mkdir()
    (build / 'controls').mkdir()
    helper_snapshots = {}
    for path, digest in HELPERS.items():
        snapshot = build / 'controls' / Path(path).name
        shutil.copyfile(path, snapshot)
        need(sha(snapshot) == digest, 'helper changed during staging: ' + path)
        helper_snapshots[str(snapshot)] = digest
    shutil.copyfile(plan_path, build / 'source-plan.json')
    shutil.copyfile(pins_path, build / 'source-pins.json')
    need(sha(build / 'source-plan.json') == parsed_hashes[str(plan_path)] and
         sha(build / 'source-pins.json') == parsed_hashes[str(pins_path)], 'copied plan/pins differ from parsed bytes')
    need(all(sha(path) == digest for path, digest in parsed_hashes.items()), 'plan/pins changed during staging')
    for name, source in sources.items():
        shutil.copyfile(source, build / (name + '.v'))
        need(sha(build / (name + '.v')) == pins[name], 'staged source changed: ' + name)
    identity = {'schema': 'rocq_incremental_linux_identity_v1', 'driver_sha256': HELPERS[str(Path(__file__).resolve())],
                'plan_sha256': parsed_hashes[str(plan_path)], 'source_pins_sha256': parsed_hashes[str(pins_path)],
                'tool_sha256': tool_hashes, 'library_sha256': library_hashes, 'runtime': runtime,
                'helpers': HELPERS, 'helper_snapshots': helper_snapshots,
                'profile': args.profile, 'compile_only': args.compile_only, 'keep_going': keep_going,
                'compiler_timing': keep_going,
                'resource_contract': resource_contract(args.profile),
                'origins': [{'path': str(p), 'identity_sha256': origins.hash(p / 'identity.json')}
                            for p in origins.directories], **FLAGS}
    if short:
        identity['trial_seconds'] = 45
    exclusive_json(build / 'identity.json', identity)
    # Receipts refer only to immutable build-local controls. Live input changes
    # are guarded now, but cannot invalidate a valid compile on a later retry.
    controls = {**helper_snapshots, **{str(p): sha(p) for p in
                (build / 'source-plan.json', build / 'source-pins.json', build / 'identity.json')}}
    watched = {**HELPERS, **parsed_hashes, **controls}
    result = {'schema': 'rocq_incremental_linux_result_v1', 'status': 'failed', 'compile_only': args.compile_only,
              'recursive_kernel_checked': False, 'partial_certificate_issued': False,
              'reused_modules': [], 'compiled_modules': [], 'commands': [],
              'failed_modules': {}, 'blocked_modules': {}, **FLAGS}
    objects, markers, timeouts = {}, {}, {}
    def guard():
        for path, digest in watched.items():
            need(sha(path) == digest, 'driver/control changed: ' + path)
    def execute(command, inputs, outputs, policy):
        guard()
        inputs = list(inputs) + [Path(p) for p in controls]
        attempt, receipt = fresh.run_with_dependency_identity(fresh.DEPENDENCY_HELPER_SHA256,
            command, build, build / 'evidence', inputs, outputs,
            policy['timeout_seconds'], policy['rss_cap_bytes'], policy['reserve_bytes'])
        ref = {'receipt': str(attempt / 'receipt.json'), 'receipt_sha256': sha(attempt / 'receipt.json')}
        result['commands'].append(ref)
        fresh.verify_policy(receipt, policy)
        timed_out = rocq_timeout.is_timeout(receipt)
        if (keep_going and command[0] == str(tools['coqc']) and outputs
                and (receipt['status'] == 'command_failed' or timed_out)):
            guard()
            diagnostic = (attempt, receipt, command, build, inputs, outputs[0], tool_hashes['coqc'])
            verify_diagnostic(*diagnostic)
            if timed_out:
                name = outputs[0].stem
                expected = {str(build / (n + '.vo')): objects[n] for n in entries[name]['imports']}
                expected[str(build / (name + '.v'))] = pins[name]
                need(receipt['inputs'] == {**expected, **controls}, 'timeout source or predecessor changed')
                timeouts[name] = diagnostic
            raise CompilerDiagnostic(ref)
        need(receipt['status'] == 'command_passed_not_proof_accepted', 'command failed: ' + str(attempt))
        fresh.checked_receipt(ref, command, build, inputs, outputs, tool_hashes[Path(command[0]).name])
        guard()
        return attempt, ref
    try:
        for name, option, pattern in [('coqc', '--version', r'version 9\.2(?:\.0)?(?:\s|$).*OCaml 5\.4\.1'),
                                      ('ocamlc', '-version', r'^5\.4\.1\s*$'),
                                      ('coqc', '-where', '^' + re.escape(runtime['ROCQLIB']) + r'\s*$')]:
            attempt, _ = execute([str(tools[name]), option], [], [], fresh.runner_policy(30, GIB))
            need(re.search(pattern, (attempt / 'command.log').read_text(), re.S), 'toolchain version/library mismatch')
        source_inputs = [build / (name + '.v') for name in order]
        attempt, ref = execute([str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] +
                               [name + '.v' for name in order], source_inputs, [], fresh.runner_policy(120, GIB))
        names = (attempt / 'command.log').read_text().split()
        need(all(re.fullmatch(r'(?:\./)?[A-Za-z][A-Za-z0-9_]*\.v', name) for name in names), 'unexpected coqdep sort output')
        sorted_order = [Path(name).stem for name in names]
        fresh.validate_order(sorted_order, entries, order)
        exclusive_json(build / 'coqdep.json', {'order': sorted_order, **ref})
        attempt, ref = execute([str(tools['coqdep']), '-R', '.', 'ConLeche'] +
                               [name + '.v' for name in order], source_inputs, [], fresh.runner_policy(120, GIB))
        adjacency = fresh.dependency_adjacency((attempt / 'command.log').read_text(), entries, build, args.prefix.resolve())
        exclusive_json(build / 'dependency-adjacency.json', {'imports': adjacency, **ref})
        for index, name in enumerate(sorted_order):
            entry = entries[name]; source, obj = build / (name + '.v'), build / (name + '.vo')
            missing = [dep for dep in entry['imports'] if dep not in objects]
            if missing:
                need(keep_going and all(dep in result['failed_modules'] or dep in result['blocked_modules']
                                        for dep in missing), 'missing dependency without a recorded failure')
                result['blocked_modules'][name] = missing
                print(f'{index + 1}/{len(order)} {name}: blocked by {", ".join(missing)}', flush=True)
                continue
            dependencies = {dep: objects[dep] for dep in entry['imports']}
            candidate = origins.select(name, entry, dependencies)
            marker = {'module': name, 'source_sha256': pins[name],
                      'dependencies': {dep: {'object_sha256': digest} for dep, digest in dependencies.items()}, **FLAGS}
            if candidate:
                need(sha(candidate['object']) == candidate['object_sha256'], 'origin object changed before copy')
                shutil.copyfile(candidate['object'], obj)
                need(sha(obj) == candidate['object_sha256'], 'copied object differs')
                marker.update(kind='reused_successful_linux_compile', object_sha256=candidate['object_sha256'],
                              original_compile_receipt=candidate['original_compile_receipt'],
                              origin_marker=candidate['origin_marker'])
                result['reused_modules'].append(name)
            else:
                policy = compile_policy(identity, name, pins[name])
                try:
                    _, ref = execute(compiler_command(tools['coqc'], name, identity),
                                     [source] + [build / (dep + '.vo') for dep in entry['imports']], [obj], policy)
                except CompilerDiagnostic as error:
                    result['failed_modules'][name] = error.args[0]
                    print(f'{index + 1}/{len(order)} {name}: failed {error.args[0]["receipt"]}', flush=True)
                    continue
                marker.update(kind='compiled', object_sha256=sha(obj), resource_policy=policy, **ref)
                result['compiled_modules'].append(name)
            objects[name] = marker['object_sha256']
            marker_path = build / 'compiled' / (name + '.json')
            exclusive_json(marker_path, marker)
            markers[name] = sha(marker_path)
            print(f'{index + 1}/{len(order)} {name}: {marker["kind"]}', flush=True)
        # Recheck current compilation/copy closure before any kernel entry.
        need(len(markers) + len(result['failed_modules']) + len(result['blocked_modules']) == len(order),
             'incomplete module accounting')
        for name in markers:
            need(sha(build / 'compiled' / (name + '.json')) == markers[name], 'compiled/copied marker changed: ' + name)
            need(sha(build / (name + '.v')) == pins[name] and sha(build / (name + '.vo')) == objects[name],
                 'staged source/object changed: ' + name)
            marker = json.loads((build / 'compiled' / (name + '.json')).read_text())
            if marker['kind'] == 'compiled':
                inputs = [build / (name + '.v')] + [build / (dep + '.vo') for dep in entries[name]['imports']]
                fresh.checked_receipt(marker, compiler_command(tools['coqc'], name, identity),
                                      build, inputs + [Path(p) for p in controls], [build / (name + '.vo')], tool_hashes['coqc'])
                fresh.verify_policy(json.loads(Path(marker['receipt']).read_text()), compile_policy(identity, name, pins[name]))
        # Only a kernel command separates the pre-audit and final validation.
        # Compile-only builds still undergo the full final checks below.
        if not args.compile_only:
            need(len(markers) == len(order), 'incomplete build before kernel')
            origins.recheck(); guard()
            origins.release_for_kernel()
            need(fresh.libraries(args.prefix.resolve()) == library_hashes, 'toolchain/library changed')
            inputs = [build / (name + suffix) for name in order for suffix in ('.v', '.vo')]
            # Keep the constant trace in the ordinary, hashed command log for
            # long integrated runs. Verbosity grants no partial audit credit.
            flags = [] if args.profile in TRACED_PROFILES else ['-silent']
            attempt, ref = execute([str(tools['coqchk']), *flags, '-o', '-R', '.', 'ConLeche'] +
                                   ['ConLeche.' + name for name in targets], inputs, [], policies(args.profile))
            summary = fresh.kernel_summary((attempt / 'command.log').read_text())
        origins.recheck(); guard()
        need(fresh.libraries(args.prefix.resolve()) == library_hashes and
             {name: sha(path) for name, path in tools.items()} == tool_hashes, 'toolchain changed during build')
        need(all(sha(path) == pins[name] for name, path in sources.items()), 'selected source changed during build')
        need(all(sha(build / 'compiled' / (name + '.json')) == digest for name, digest in markers.items()),
             'compiled/copied marker changed during final validation')
        for name, diagnostic in timeouts.items():
            ref = result['failed_modules'][name]
            need(sha(ref['receipt']) == ref['receipt_sha256'], 'timeout receipt changed: ' + name)
            verify_diagnostic(*diagnostic)
        prefix = f'{len(timeouts)} compiler timeouts, ' if timeouts else ''
        need(not result['failed_modules'], prefix +
             f"{len(result['failed_modules']) - len(timeouts)} source errors, {len(result['blocked_modules'])} blocked modules")
        if args.compile_only:
            result['status'] = 'compiled_diagnostic_not_kernel_checked'
        else:
            result.update(status='recursive_kernel_checked_not_correspondence_accepted',
                          recursive_kernel_checked=True, assumption_categories=summary, kernel_receipt=ref)
    except BaseException as error:
        result.update(status='failed', failure=str(error), traceback=traceback.format_exc())
        raise
    finally:
        result['origin_metadata_and_artifact_hashes'] = {str(p): h for p, h in sorted(origins.hashes.items())}
        exclusive_json(build / 'result.json', result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--origin', type=Path, action='append', default=[])
    parser.add_argument('--prefix', type=Path, required=True)
    parser.add_argument('--plan', type=Path)
    parser.add_argument('--source-pins', type=Path)
    parser.add_argument('--source-root', type=Path, action='append', default=[])
    parser.add_argument('--build', type=Path)
    parser.add_argument('--profile', choices=('main', 'agua', 'agua-elf', *TRACED_PROFILES))
    parser.add_argument('--compile-only', action='store_true', help='Diagnostic compilation; no recursive kernel credit')
    parser.add_argument('--keep-going', action='store_true',
                        help='With --compile-only, time proof commands, finish independent modules after source errors or verified wall timeouts and exit nonzero')
    parser.add_argument('--short-trials', action='store_true',
                        help='With --compile-only --keep-going, cap each new coqc compile at 45 seconds')
    parser.add_argument('--check-origins', action='store_true', help='Read-only receipt/object compatibility check; no proof jobs')
    args = parser.parse_args()
    if args.short_trials and not args.keep_going:
        parser.error('--short-trials requires --compile-only --keep-going')
    if args.keep_going and (args.check_origins or not args.compile_only):
        parser.error('--keep-going is only for --compile-only builds')
    if not args.check_origins and any(getattr(args, name) is None for name in ('plan', 'source_pins', 'build', 'profile')):
        parser.error('building requires --plan, --source-pins, --build and --profile')
    for name in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM'):
        need(not os.environ.get(name), 'unsupported ambient override: ' + name)
    prefix = args.prefix.resolve(strict=True); runtime = runtime_paths(prefix)
    need(all(Path(path).is_dir() for path in runtime.values()), 'missing pinned runtime directory')
    tools = {name: prefix / 'bin' / name for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    tool_hashes = {name: sha(path) for name, path in tools.items()}
    library_hashes = fresh.libraries(prefix); need(library_hashes, 'empty toolchain inventory')
    origins = Origins(args.origin, tool_hashes, library_hashes, runtime)
    if args.check_origins:
        print(json.dumps(inspect_origins(origins), sort_keys=True))
        return
    os.environ.update(runtime)
    os.environ['PATH'] = str(prefix / 'bin') + os.pathsep + os.environ.get('PATH', '')
    result = run_build(args, tools, tool_hashes, library_hashes, runtime, origins)
    print(json.dumps({'status': result['status'], 'compiled': len(result['compiled_modules']),
                      'reused': len(result['reused_modules']), 'recursive_kernel_checked': result['recursive_kernel_checked'], **FLAGS}))


if __name__ == '__main__':
    main()
