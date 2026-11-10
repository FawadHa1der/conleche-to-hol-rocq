#!/usr/bin/env python3
"""Generate kernel equalities between compiled functions and actual assembly.

The only Python selection is each function's source-line interval. Rocq parses
those unchanged bytes and computes the compiler. This diagnostic equality is a
component; its connection to the complete artifact parser/Segment still has to
be composed before a whole-artifact execution theorem can be claimed.
"""
import argparse,hashlib,importlib.util,json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
SPEC=importlib.util.spec_from_file_location('embed_checker',Path(__file__).with_name('embed_checker.py'))
EMBED=importlib.util.module_from_spec(SPEC);SPEC.loader.exec_module(EMBED)
SHA='87089d5c952182bd43d0347dcf3876c0d722c35400468721f475b0737e783adf'

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path);ap.add_argument('--first',type=int,default=0);ap.add_argument('--count',type=int,default=1)
    ap.add_argument('--functions-per-module',type=int,default=32)
    args=ap.parse_args();args.output.mkdir(parents=True,exist_ok=True)
    artifact=(ROOT/'con-agua-hol-light/artifact/checker.s').read_bytes()
    if hashlib.sha256(artifact).hexdigest()!=SHA:raise SystemExit('pinned assembly changed')
    lines=artifact.decode('ascii').split('\n')
    _,functions=EMBED.read_program(ROOT/'con-agua-hol-light/artifact/staged/checker-inlined.prog')
    labels={line[:-1]:i for i,line in enumerate(lines) if line.startswith('ca_f_') and line.endswith(':')}
    positions=sorted(labels.values())
    generated=[]
    for index in range(args.first,min(args.first+args.count,len(functions))):
        name=functions[index][0];start=labels['ca_f_'+name]
        nexts=[i for i in positions if i>start]
        end=min(nexts) if nexts else next(i for i in range(start+1,len(lines)) if lines[i].startswith('.section'))
        raw=lines[start:end]
        ident=f'AguaCheckerCode{index:04d}'
        text=EMBED.HEADER+'''From ConLeche Require Import X64Parse AguaLCompileFunction AguaLBinaryProgram AguaLCompileChunks AguaCheckerTable AguaCheckerCompilerTrees AguaCheckerInlinedProgram.
Import X64Parse AguaLCompileFunction AguaLBinaryProgram AguaLCompileChunks.
'''
        text+=f'From ConLeche Require Import AguaCheckerInlinedPart{index//args.functions_per_module:03d}.\n'
        text+=f'(** Artifact SHA-256 {SHA}; source lines {start+1} through {end}. *)\n'
        text+=f'Definition {ident}Lines : list string := [\n'+ ';\n'.join(EMBED.string(line) for line in raw)+'].\n'
        text+=f'Lemma {ident}_parsed : chunkValid Text Text {ident}Lines=true.\nProof. vm_compute; reflexivity. Qed.\n'
        text+=f'''Definition {ident}Chunk : certifiedChunk :=
  @CertifiedChunk Text Text {ident}Lines (decoded Text {ident}Lines)
    (@chunkValid_spec Text Text {ident}Lines {ident}_parsed).
Theorem {ident}_compiled :
  compileFunction (projectTable checkerTable) (nres checkerTable) checkerResultsTree checkerStackTree {EMBED.string(name)} AguaCheckerInlinedFn{index:04d}
  = code (decoded Text {ident}Lines).
Proof. rewrite <- binary_function_correct; vm_compute; reflexivity. Qed.
Print Assumptions {ident}_compiled.
'''
        (args.output/(ident+'.v')).write_text(text)
        generated.append((index,ident,text,start,end))
    batches=[]
    for first in range(0,len(generated),32):
        chunk=generated[first:first+32]
        module=f'AguaCheckerCodeBatch{chunk[0][0]//32:03d}'
        batch_text='\n'.join(item[2] for item in chunk)
        cs='['+';'.join(item[1]+'Chunk' for item in chunk)+']'
        batch_text+=f'Definition {module}Chunks : list certifiedChunk := {cs}.\n'
        if chunk[0][0]%args.functions_per_module==0 and (len(chunk)==args.functions_per_module or chunk[-1][0]==len(functions)-1):
            batch_text+=f'''Lemma {module}_compilation :
  CompiledChunks (projectTable checkerTable) (nres checkerTable) checkerResultsTree checkerStackTree
    AguaCheckerInlinedChunk{chunk[0][0]//args.functions_per_module:03d} {module}Chunks.
Proof. unfold CompiledChunks.
'''
            batch_text+=''.join(f'  apply Forall2_cons; [exact {item[1]}_compiled|].\n' for item in chunk)
            batch_text+='  apply Forall2_nil.\nQed.\n'
        (args.output/(module+'.v')).write_text(batch_text)
        batches.append({'module':module,'first':chunk[0][0],'last':chunk[-1][0]})
    (args.output/'code-comparisons.json').write_text(json.dumps({'artifact_sha256':SHA,'batches':batches,'functions':[{'index':item[0],'module':item[1],'source_start':item[3],'source_end':item[4]} for item in generated]},indent=2)+'\n')
    print(f'Generated comparisons for functions {args.first}..{min(args.first+args.count,len(functions))-1}')

if __name__=='__main__':main()
