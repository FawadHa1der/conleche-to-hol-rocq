#!/usr/bin/env python3
"""Generate literal-source repartitioning proof into the certified checker.s.

The kernel checks that the program's function/trampoline chunks contain exactly
an uninterrupted interval of the already-certified artifact source. No position,
parser result or semantic correspondence is trusted from this generator.
"""
import argparse,hashlib,importlib.util,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
SPEC=importlib.util.spec_from_file_location('embed_checker',Path(__file__).with_name('embed_checker.py'))
EMBED=importlib.util.module_from_spec(SPEC);SPEC.loader.exec_module(EMBED)
SHA='87089d5c952182bd43d0347dcf3876c0d722c35400468721f475b0737e783adf'

def chunk_list(first,last):return '['+';'.join(f'chunk{i:04d}' for i in range(first,last))+']'
def emit_partial(ident,lines,start,end):
    return f'''Definition {ident}Source : list string := [
'''+ ';\n'.join(EMBED.string(l) for l in lines)+f'''].
Lemma {ident}_valid : chunkValid {start} {end} {ident}Source=true.
Proof. vm_compute; reflexivity. Qed.
Definition {ident} : certifiedChunk :=
  @CertifiedChunk {start} {end} {ident}Source (decoded {start} {ident}Source)
    (@chunkValid_spec {start} {end} {ident}Source {ident}_valid).
'''
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('output',type=Path)
    ap.add_argument('--chunk-lines',type=int,default=500);ap.add_argument('--chunks-per-module',type=int,default=10)
    a=ap.parse_args();out=a.output
    artifact=(ROOT/'con-agua-hol-light/artifact/checker.s').read_bytes()
    if hashlib.sha256(artifact).hexdigest()!=SHA:raise SystemExit('pinned assembly changed')
    lines=artifact.decode('ascii').split('\n');first=lines.index('ca_enter:')
    metadata=json.loads((out/'code-comparisons.json').read_text());end=metadata['functions'][-1]['source_end']
    low=first//a.chunk_lines;high=(end+a.chunk_lines-1)//a.chunk_lines
    limit=min(len(lines),high*a.chunk_lines);total=(len(lines)+a.chunk_lines-1)//a.chunk_lines
    tail_section='Text'
    for line in lines[end:limit]:
        if line=='.text':tail_section='Text'
        elif line=='.section .rodata':tail_section='Rodata'
        elif line=='.section .note.GNU-stack,"",@progbits':tail_section='Note'
    text='''From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Parse X64Layout X64ChunkComposition X64Artifact AguaLCompileProgram AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerCodeProgram.
Import ListNotations X64 X64Parse X64Layout X64ChunkComposition AguaLCompileProgram.
Open Scope string_scope.
Open Scope list_scope.
'''
    text+='From ConLeche Require Import '+' '.join(f'X64Artifact{i:03d}' for i in range((total+a.chunks_per_module-1)//a.chunks_per_module))+'.\n'
    text+='Local Opaque decoded.\n'
    text+=emit_partial('checkerBeforeProgram',lines[low*a.chunk_lines:first],'Text','Text')
    text+=emit_partial('checkerAfterProgram',lines[end:limit],'Text',tail_section)
    text+=f'Definition checkerCoveredChunks : list certifiedChunk := {chunk_list(low,high)}.\n'
    text+='Definition checkerRepartitioned : list certifiedChunk := [checkerBeforeProgram]++checkerProgramChunks++[checkerAfterProgram].\n'
    text+=f'''Lemma checker_covered_valid : joinsValid Text {tail_section} checkerCoveredChunks=true.
Proof. reflexivity. Qed.
Lemma checker_repartitioned_valid : joinsValid Text {tail_section} checkerRepartitioned=true.
Proof. reflexivity. Qed.
Theorem checker_program_source_interval : joinsSource checkerCoveredChunks=joinsSource checkerRepartitioned.
Proof. reflexivity. Qed.
Lemma checker_repartitioned_file : joinsFile checkerCoveredChunks=joinsFile checkerRepartitioned.
Proof. eapply certified_repartition; [exact checker_covered_valid|exact checker_repartitioned_valid|exact checker_program_source_interval]. Qed.
Theorem checker_compiled_program_segment : exists k,
  Segment (code checkerFile) k (compileProgram checkerTable AguaCheckerInlinedProgram "check").
Proof.
  rewrite checker_program_compiled; apply contains_segment.
  eapply contains_transitive with (b:=code (joinsFile checkerCoveredChunks)).
  - rewrite checker_repartitioned_file; unfold checkerRepartitioned; apply chunks_middle_contains.
  - unfold checkerFile,checkerChunks.
    change (Contains (code (joinsFile checkerCoveredChunks))
      (code (joinsFile ({chunk_list(0,low)}++checkerCoveredChunks++{chunk_list(high,total)})))).
    apply chunks_middle_contains.
Qed.
Print Assumptions checker_compiled_program_segment.
'''
    (out/'AguaCheckerArtifactLink.v').write_text(text)
    entry=json.loads((out/'checker-obligations.json').read_text())['entry_index']
    execution=f'''(** Concrete checker assembly execution, conditional only on the physical
    external ABI/heap and Host layout. Source/staging refinement and initial
    driver allocation are separate obligations; no acceptance claim is made. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable AguaLDeclaredHeap
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineInput AguaLTrampolineExit AguaLProgramCompiler
  AguaLMinimumTableCheck X64Artifact AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart{entry//32:03d}
  AguaCheckerWF AguaCheckerEntry AguaCheckerArtifactLink.
Import X64Words X64 X64Parse X64Layout AguaLTable AguaLDeclaredHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineExit AguaLProgramCompiler AguaLMinimumTableCheck.
Open Scope string_scope.
Set Implicit Arguments.
Theorem checker_artifact_compiler_correct (h:Host (code checkerFile)) G fuel m vs sp original target :
  layoutTable G=checkerTable -> LayoutOk G ->
  TrampolineInput G vs sp target original -> MemRel G m (dmem original) -> entryArguments G=0%nat ->
  DeclaredHeap checkerTable m -> (stackLow G+8<=stackHigh G)%nat ->
  (U (regs original RSI)<=Z.of_nat fuel)%Z ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.run AguaCheckerInlinedProgram fuel "check" vs m))
    (State original (labels (hostExecutable h) "ca_enter")).
Proof.
  intros Table Layout Input Memory Arity Domain Room Fuel.
  destruct checker_compiled_program_segment as [start Whole].
  eapply (@compile_program_correct (code checkerFile) h G AguaCheckerInlinedProgram "check" start
    AguaCheckerInlinedFn{entry:04d} fuel m vs sp original target).
  - exact Layout.
  - rewrite Table; exact checker_program_wf.
  - exact checker_entry_lookup.
  - rewrite Table; exact Whole.
  - exact Input.
  - exact Memory.
  - rewrite checker_entry_arity,Arity; reflexivity.
  - rewrite Table; exact Domain.
  - eapply minimum_table_check_sound; [rewrite Table; exact checker_minimum_valid|exact Layout|exact Memory].
  - exact Room.
  - exact Fuel.
Qed.
Print Assumptions checker_artifact_compiler_correct.
'''
    (out/'AguaCheckerArtifactCompiler.v').write_text(execution)
    (out/'artifact-link.json').write_text(json.dumps({'artifact_sha256':SHA,'covered_chunks_first':low,'covered_chunks_end':high,'program_lines_start':first,'program_lines_end':end,'source_equivalence':'Kernel equality of unchanged literal source lines; compiled directives are linked by checked per-function equalities.'},indent=2)+'\n')
    print(f'Generated source-interval linkage through artifact chunks {low}..{high-1}.')
if __name__=='__main__':main()
