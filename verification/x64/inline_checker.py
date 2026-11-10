#!/usr/bin/env python3
"""Generate kernel obligations for the exact upstream checker inlining round.

The literal index tree and per-function equalities are untrusted inputs to Rocq
computation. No semantic correspondence is asserted without the generic proved
inliner theorem and all 1,819 checked function equations.
"""
import argparse
import importlib.util
import json
from pathlib import Path

SPEC = importlib.util.spec_from_file_location('embed_checker', Path(__file__).with_name('embed_checker.py'))
EMBED = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(EMBED)


def name_code(name):
    result = 0
    for byte in reversed(name.encode('ascii')):
        result = byte + 1 + 257 * result
    return result


def insert(tree, key, value):
    if tree is None:
        return [None, key, value, None]
    left, root, old_value, right = tree
    if key == root:
        raise ValueError('duplicate name code')
    if key < root:
        return [insert(left, key, value), root, old_value, right]
    return [left, root, old_value, insert(right, key, value)]


def has_call(node):
    return isinstance(node, list) and (bool(node) and node[0] == 'call'
        or any(has_call(child) for child in node))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('export', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--functions-per-module', type=int, default=32)
    args = parser.parse_args()
    if args.functions_per_module < 1:
        parser.error('positive module size required')
    _, source = EMBED.read_program(args.export / 'checker.prog')
    _, target = EMBED.read_program(args.export / 'checker-inlined.prog')
    if [f[0] for f in source] != [f[0] for f in target]:
        raise ValueError('inliner changed function names/order')
    tree = None
    for index in reversed(range(len(source))):
        tree = insert(tree, name_code(source[index][0]), index)
    header = EMBED.HEADER + '''From ConLeche Require Import AguaLInlinePass AguaLInlineRun AguaLInlineProgram AguaCheckerSourceProgram AguaCheckerInlinedProgram.
Import AguaLInlinePass AguaLInlineRun AguaLInlineProgram.
'''
    index_text = header + f'Definition checkerIndexTree : ntree := {EMBED.tree_literal(tree)}.\n'
    index_text += '''Theorem checker_index_tree : indexTree AguaCheckerSourceProgram=Some checkerIndexTree.
Proof. vm_compute; reflexivity. Qed.
Definition checkerInlineEnvironment := environmentOf 80 checkerIndexTree AguaCheckerSourceProgram.
Print Assumptions checker_index_tree.
'''
    (args.output / 'AguaCheckerInlineIndex.v').write_text(index_text)
    modules = []
    for start in range(0, len(source), args.functions_per_module):
        part = start // args.functions_per_module
        module = f'AguaCheckerInlineBatch{part:03d}'
        modules.append(module)
        text = header + f'From ConLeche Require Import AguaCheckerInlineIndex AguaCheckerSourcePart{part:03d} AguaCheckerInlinedPart{part:03d}.\n'
        # The last prelude-key functions repeat the entire ROM many times.
        # Preserve already-checked batches and use the structural leaf theorem
        # for unchanged leaves in the final batches, avoiding eager quotation
        # of thousands of repeated byte lists in the equality proof.
        if part >= 55:
            text += 'From ConLeche Require Import AguaLInlineLeafIdentity.\nImport AguaLInlineLeafIdentity.\n'
        for index in range(start, min(len(source), start + args.functions_per_module)):
            proof = 'rewrite <- binary_inline_function_correct; vm_compute; reflexivity.'
            if part >= 55 and source[index] == target[index] and not has_call(source[index][3]):
                proof = (f'transitivity AguaCheckerSourceFn{index:04d}; '
                         '[apply inline_function_leaf_checked; vm_compute; reflexivity|reflexivity].')
            text += f'''Lemma checker_inline_function_{index:04d} :
  inlineFunction checkerInlineEnvironment AguaCheckerSourceFn{index:04d}=AguaCheckerInlinedFn{index:04d}.
Proof. {proof} Qed.
Print Assumptions checker_inline_function_{index:04d}.
'''
        text += f'''Lemma checker_inline_chunk_{part:03d} :
  map (fun entry=>(fst entry,inlineFunction checkerInlineEnvironment (snd entry))) AguaCheckerSourceChunk{part:03d}=AguaCheckerInlinedChunk{part:03d}.
Proof. unfold AguaCheckerSourceChunk{part:03d}; cbn [map fst snd].
'''
        text += '  rewrite ' + ','.join(f'checker_inline_function_{index:04d}' for index in range(start, min(len(source), start + args.functions_per_module))) + '; reflexivity.\nQed.\n'
        (args.output / f'{module}.v').write_text(text)
    text = header + 'From ConLeche Require Import AguaCheckerInlineIndex ' + ' '.join(modules) + '.\n'
    text += '''Theorem checker_inline_round : inlineRound 80 checkerIndexTree AguaCheckerSourceProgram=AguaCheckerInlinedProgram.
Proof. unfold inlineRound; change (map (fun entry=>(fst entry,inlineFunction checkerInlineEnvironment (snd entry))) AguaCheckerSourceProgram=AguaCheckerInlinedProgram).
  unfold AguaCheckerSourceProgram,AguaCheckerInlinedProgram; rewrite !map_app.
'''
    text += '  rewrite ' + ','.join(f'checker_inline_chunk_{i:03d}' for i in range(len(modules))) + '; reflexivity.\nQed.\n'
    text += '''Theorem checker_inlined_run_ref fuel name arguments memory :
  RunRef (AguaL.run AguaCheckerSourceProgram (Datatypes.S fuel) name arguments memory)
    (AguaL.run AguaCheckerInlinedProgram fuel name arguments memory).
Proof. rewrite <- checker_inline_round; apply inline_round_run_ref; exact checker_index_tree. Qed.
Print Assumptions checker_inlined_run_ref.
'''
    (args.output / 'AguaCheckerInlineProgram.v').write_text(text)
    heap_compiler = '''(** Exact checker assembly execution for the original unrestricted source heap.
    The finite restriction is internal to the proof; physical input and Host
    assumptions are unchanged from the checked compiler artifact theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineExit
  AguaLHeapRestriction AguaLHeapRepresentation AguaLHeapExecution AguaLHeapOutcome
  X64Artifact AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerWF AguaCheckerArtifactCompiler.
Import X64Words X64 X64Parse X64Layout AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineExit AguaLHeapRestriction AguaLHeapRepresentation AguaLHeapExecution AguaLHeapOutcome.
Open Scope string_scope.
Set Implicit Arguments.
Theorem checker_artifact_heap_correct (h:Host (code checkerFile)) G fuel m vs sp original target :
  layoutTable G=checkerTable -> LayoutOk G ->
  TrampolineInput G vs sp target original -> MemRel G m (dmem original) -> entryArguments G=0%nat ->
  (stackLow G+8<=stackHigh G)%nat -> (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.run AguaCheckerInlinedProgram fuel "check" vs m))
    (State original (labels (hostExecutable h) "ca_enter")).
Proof.
  intros Table Layout Input Memory Arity Room Fuel.
  eapply heap_eventually_returned.
  - apply restricted_run_eq; rewrite Table; exact checker_program_wf.
  - eapply checker_artifact_compiler_correct; try eassumption.
    + eapply heap_memrel; [apply restrict_equivalent|exact Memory].
    + rewrite <-Table; apply restrict_declared.
Qed.
Print Assumptions checker_artifact_heap_correct.
'''
    (args.output / 'AguaCheckerArtifactHeapCompiler.v').write_text(heap_compiler)
    source_compiler = '''(** Actual checker.s outcomes transported to the pre-inlining source
    program. Initial driver allocation and staged arena correctness are still
    separate obligations; the physical external assumptions are explicit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineExit AguaLInlineOutcome
  X64Artifact AguaCheckerTable AguaCheckerSourceProgram AguaCheckerArtifactHeapCompiler AguaCheckerInlineProgram.
Import X64Words X64 X64Parse X64Layout AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineExit AguaLInlineOutcome.
Open Scope string_scope.
Set Implicit Arguments.
Theorem checker_artifact_source_correct (h:Host (code checkerFile)) G fuel m vs sp original target :
  layoutTable G=checkerTable -> LayoutOk G ->
  TrampolineInput G vs sp target original -> MemRel G m (dmem original) -> entryArguments G=0%nat ->
  (stackLow G+8<=stackHigh G)%nat ->
  (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.run AguaCheckerSourceProgram (Datatypes.S fuel) "check" vs m))
    (State original (labels (hostExecutable h) "ca_enter")).
Proof.
  intros Table Layout Input Memory Arity Room Fuel.
  eapply eventually_returned_ref; [apply checker_inlined_run_ref|].
  eapply checker_artifact_heap_correct; eassumption.
Qed.
Print Assumptions checker_artifact_source_correct.
'''
    (args.output / 'AguaCheckerSourceCompiler.v').write_text(source_compiler)
    (args.output / 'inline-comparisons.json').write_text(json.dumps({
        'threshold': 80, 'rounds': 1, 'function_count': len(source),
        'leaf_identity_start_batch': 55,
        'modules': ['AguaCheckerInlineIndex'] + modules + ['AguaCheckerInlineProgram', 'AguaCheckerArtifactHeapCompiler', 'AguaCheckerSourceCompiler'],
        'boundary': 'Each literal equality is checked by the kernel; semantics use the proved exact source inliner.'
    }, indent=2) + '\n')
    print(f'Generated {len(source)} function inlining obligations in {len(modules)} batches.')


if __name__ == '__main__':
    main()
