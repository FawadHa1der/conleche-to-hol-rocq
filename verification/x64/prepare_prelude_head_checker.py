#!/usr/bin/env python3
"""Recover exact original prepare_prelude reads and guards from successful invocation."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='prepare_prelude');body=functions[index][3]
 for _ in range(4):
  if body[0]!='seq':raise ValueError('original prepare prefix changed')
  body=body[2]
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLPreparePreludeHead
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLPreparePreludeHead.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerPrepareAfterHead:={Encoder('AguaCheckerSource',data).stmt(body)}.
Theorem checker_prepare_prelude_head_definition:AguaCheckerSourceFn{index:04d}=FunDecl 0 7(preparePreludeHead checkerPrepareAfterHead).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prepare_prelude_head_lookup:lookup AguaCheckerSourceProgram "prepare_prelude"=Some(FunDecl 0 7(preparePreludeHead checkerPrepareAfterHead)).
Proof. rewrite <-checker_prepare_prelude_head_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerPrepareAfterHead.
Theorem checker_prepare_prelude_head fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prepare_prelude"[]s=Ok(values,final)->
 exists k signal last preludeCount count,
 fuel=Datatypes.S k/\\values=retVal signal/\\final=State(heap last)(locals s)/\\
 preludeCount=readWord(heap s)(tier0 1)(W 240)/\\count=readWord(heap s)(tier0 67)(W 0)/\\
 U preludeCount<=U count/\\U count<576460752303423488/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerPrepareAfterHead
 (setLoc(setLoc(State(heap s)(localsInit[]))0 preludeCount)1 count)=Ok(signal,last).
Proof.
 intro Run;destruct(@invoke_body AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prepare_prelude"
 (FunDecl 0 7(preparePreludeHead checkerPrepareAfterHead))[]s values final checker_prepare_prelude_head_lookup Run)
 as(signal & last & Body & Values & Final).
 destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(preparePreludeHead checkerPrepareAfterHead)
 (State(heap s)(localsInit[]))=Ok(signal,last))in Body.
 destruct(prepare_prelude_head AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareAfterHead
 (State(heap s)(localsInit[]))signal last Body)as(preludeCount & count & PreludeRead & CountRead & Prelude & Count & Order & Bound & Tail).
 exists fuel,signal,last,preludeCount,count;exact(conj eq_refl(conj Values(conj Final(conj Prelude(conj Count(conj Order(conj Bound Tail))))))).
Qed.
Print Assumptions checker_prepare_prelude_head.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPreparePreludeHead.v').write_text(text)
 print('Generated original preparation call prefix with derived count/address guards.')
if __name__=='__main__':main()
