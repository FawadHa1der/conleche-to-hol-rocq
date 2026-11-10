#!/usr/bin/env python3
"""Emit kernel obligations for the exact exported checker and its compiled text.

This untrusted generator selects literals and lemma applications only. Every
compiler, WF and parser claim is checked by Rocq; the source/staging refinement
and assembly Host boundary remain separate obligations.
"""
import argparse,hashlib,importlib.util,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
SPEC=importlib.util.spec_from_file_location('embed_checker',Path(__file__).with_name('embed_checker.py'))
EMBED=importlib.util.module_from_spec(SPEC);SPEC.loader.exec_module(EMBED)
SHA='87089d5c952182bd43d0347dcf3876c0d722c35400468721f475b0737e783adf'

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('output',type=Path)
    a=ap.parse_args();out=a.output
    _,functions=EMBED.read_program(ROOT/'con-agua-hol-light/artifact/staged/checker-inlined.prog')
    entry=next(i for i,(name,*_) in enumerate(functions) if name=='check')
    hdr=EMBED.HEADER+'''From ConLeche Require Import AguaLCompilerWF AguaLBinaryWF AguaLCompileProgram AguaCheckerTable AguaCheckerInlinedProgram.
Import AguaLCompilerWF AguaLBinaryWF AguaLCompileProgram.
'''
    (out/'AguaCheckerWF.v').write_text(hdr+'''Theorem checker_program_wf : programWF checkerTable AguaCheckerInlinedProgram=true.
Proof. rewrite <- binary_program_wf_correct; vm_compute; reflexivity. Qed.
Print Assumptions checker_program_wf.
''')
    (out/'AguaCheckerEntry.v').write_text(hdr+f'''From ConLeche Require Import AguaCheckerInlinedPart{entry//32:03d}.
Theorem checker_entry_lookup : AguaL.lookup AguaCheckerInlinedProgram "check"=Some AguaCheckerInlinedFn{entry:04d}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_entry_params : entryParams AguaCheckerInlinedProgram "check"=0%nat.
Proof. unfold entryParams; rewrite checker_entry_lookup; reflexivity. Qed.
Theorem checker_entry_arity : AguaL.nparams AguaCheckerInlinedFn{entry:04d}=0%nat.
Proof. reflexivity. Qed.
Print Assumptions checker_entry_lookup.
''')
    artifact=(ROOT/'con-agua-hol-light/artifact/checker.s').read_bytes()
    if hashlib.sha256(artifact).hexdigest()!=SHA:raise SystemExit('pinned assembly changed')
    lines=artifact.decode('ascii').split('\n');first=lines.index('ca_enter:');last=lines.index('ca_f_'+functions[0][0]+':')
    text=hdr+'''From ConLeche Require Import X64Parse AguaCheckerCompilerTrees AguaCheckerEntry.
Import X64Parse.
Definition checkerTrampolineLines : list string := [
'''+ ';\n'.join(EMBED.string(line) for line in lines[first:last])+'''].
Lemma checker_trampoline_parsed : chunkValid Text Text checkerTrampolineLines=true.
Proof. vm_compute; reflexivity. Qed.
Definition checkerTrampolineChunk : certifiedChunk :=
  @CertifiedChunk Text Text checkerTrampolineLines (decoded Text checkerTrampolineLines)
    (@chunkValid_spec Text Text checkerTrampolineLines checker_trampoline_parsed).
Theorem checker_trampoline_compiled :
  trampoline checkerTable "check" (resultOf checkerResultsTree (nres checkerTable) "check") 0 =
  code (chunkFile checkerTrampolineChunk).
Proof. vm_compute; reflexivity. Qed.
Print Assumptions checker_trampoline_compiled.
'''
    (out/'AguaCheckerTrampoline.v').write_text(text)
    batches=json.loads((out/'code-comparisons.json').read_text())['batches']
    if len(batches)!=57 or batches[0]['first']!=0 or batches[-1]['last']!=1818:
        raise SystemExit('whole program requires all 1819 function comparisons')
    text=hdr+'From ConLeche Require Import X64Parse AguaLCompileChunks AguaCheckerCompilerTrees AguaCheckerEntry AguaCheckerTrampoline '+' '.join(b['module'] for b in batches)+'.\n'
    text+='Import X64Parse AguaLCompileChunks.\n'
    text+='Definition checkerFunctionChunks : list certifiedChunk := ('+' ++ '.join(b['module']+'Chunks' for b in batches)+')%list.\n'
    text+='''Lemma checker_function_chunks_compiled :
  CompiledChunks (projectTable checkerTable) (nres checkerTable) checkerResultsTree checkerStackTree
    AguaCheckerInlinedProgram checkerFunctionChunks.
Proof. unfold AguaCheckerInlinedProgram,checkerFunctionChunks.
'''
    text+=''.join('  apply compiled_chunks_app; [exact '+b['module']+'_compilation|].\n' for b in batches[:-1])
    text+='  exact '+batches[-1]['module']+'_compilation.\nQed.\n'
    text+='''Definition checkerProgramChunks : list certifiedChunk := checkerTrampolineChunk::checkerFunctionChunks.
Theorem checker_program_compiled :
  compileProgram checkerTable AguaCheckerInlinedProgram "check"=code (joinsFile checkerProgramChunks).
Proof.
  unfold compileProgram,compileProgramTables.
  rewrite checker_results_tree,checker_stack_tree,checker_entry_params,checker_trampoline_compiled.
  rewrite (@compiled_chunks_correct _ _ _ _ _ _ checker_function_chunks_compiled); reflexivity.
Qed.
Lemma checker_program_chunks_valid : joinsValid Text Text checkerProgramChunks=true.
Proof. vm_compute; reflexivity. Qed.
Print Assumptions checker_program_compiled.
'''
    (out/'AguaCheckerCodeProgram.v').write_text(text)
    (out/'checker-obligations.json').write_text(json.dumps({'trampoline_source_start':first,'trampoline_source_end':last,'entry_index':entry,'modules':['AguaCheckerWF','AguaCheckerEntry','AguaCheckerTrampoline','AguaCheckerCodeProgram']},indent=2)+'\n')
    print(f'Generated exact checker WF, entry {entry}, trampoline lines {first+1}..{last}, and complete compiler composition obligations.')
if __name__=='__main__':main()
