#!/usr/bin/env python3
"""Extract the three literal frontend calls from the original checked check_a arena tail."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);body=next(f[3]for f in functions if f[0]=='check_a')
 for name,target in [('cap_check','2'),('pb_check','2'),('presize_tables','2'),('intern_reserved_pins','2'),('builtin_prelude','2'),('front_run','1')]:
  if body[0]!='seq' or body[1]!=['call',[target],name,[]]:raise ValueError('original entry call prefix changed')
  body=body[2]
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLRuntimeSelectedReturn AguaCheckerSourceProgram AguaCheckerPresizePrefix.
Import ListNotations X64Words X64CompilerBin AguaL AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerAfterFrontend:={Encoder('AguaCheckerSource',data).stmt(body)}.
Theorem checker_arena_frontend_calls_definition:checkerArenaTail=
 Seq(Call[2%nat]"intern_reserved_pins"[])(Seq(Call[2%nat]"builtin_prelude"[])(Seq(Call[1%nat]"front_run"[])checkerAfterFrontend)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke checkerAfterFrontend.
Theorem checker_entry_frontend_calls fuel s signal final:
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerArenaTail s=Ok(signal,final)->
 exists pinValues pinned preludeValues prelude frontValues front,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_reserved_pins"[]s=Ok(pinValues,pinned)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"builtin_prelude"[](setLocs pinned[2%nat]pinValues)=Ok(preludeValues,prelude)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_run"[](setLocs prelude[2%nat]preludeValues)=Ok(frontValues,front)/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerAfterFrontend(setLocs front[1%nat]frontValues)=Ok(signal,final).
Proof.
 rewrite checker_arena_frontend_calls_definition;intro Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[2%nat]"intern_reserved_pins"[]_ s[]signal final eq_refl Run)
 as(pinValues & pinned & PinRun & Tail1).
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[2%nat]"builtin_prelude"[]_(setLocs pinned[2%nat]pinValues)[]signal final eq_refl Tail1)
 as(preludeValues & prelude & PreludeRun & Tail2).
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[1%nat]"front_run"[]_(setLocs prelude[2%nat]preludeValues)[]signal final eq_refl Tail2)
 as(frontValues & front & FrontRun & Tail3).
 exists pinValues,pinned,preludeValues,prelude,frontValues,front;exact(conj PinRun(conj PreludeRun(conj FrontRun Tail3))).
Qed.
Print Assumptions checker_entry_frontend_calls.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerEntryFrontendCalls.v').write_text(text)
 print('Generated original check_a reserved/prelude/user call sequence.')
if __name__=='__main__':main()
