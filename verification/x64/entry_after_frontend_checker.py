#!/usr/bin/env python3
"""A non-error original entry result reaches the literal preparation call after the frontend guard."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);body=next(f[3]for f in functions if f[0]=='check_a')
 for _ in range(6):body=body[2]
 if body[0]!='seq' or body[1]!=['if',['cmp','ne',['v','1'],['c','0']],['ret',['c','1']],'skip']:raise ValueError('actual frontend return guard changed')
 body=body[2]
 if body[0]!='seq' or body[1]!=['call',['2'],'prepare_prelude',[]]:raise ValueError('actual preparation call changed')
 body=body[2]
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLRuntimeSelectedReturn AguaCheckerSourceProgram AguaCheckerEntryFrontendCalls.
Import ListNotations X64Words X64CompilerBin AguaL AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerAfterPreparation:={Encoder('AguaCheckerSource',data).stmt(body)}.
Theorem checker_after_frontend_definition:checkerAfterFrontend=
 Seq(Ite(Compare Ne(Var 1)(Const(W 0)))(Return[Const(W 1)])Skip)
 (Seq(Call[2%nat]"prepare_prelude"[])checkerAfterPreparation).
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerAfterPreparation.
Theorem checker_after_frontend_success fuel s signal final:
 retVal signal<>[W 1]->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerAfterFrontend s=Ok(signal,final)->
 locals s 1=W 0/\\exists values prepared,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prepare_prelude"[]s=Ok(values,prepared)/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerAfterPreparation(setLocs prepared[2%nat]values)=Ok(signal,final).
Proof.
 intros Accepted Run;rewrite checker_after_frontend_definition in Run.
 cbn[step evalC evalE evalCmp bind]in Run.
 destruct(eqb(locals s 1)(W 0))eqn:Zero;cbn[negb step evalArgs evalE bind]in Run.
 - apply eqb_spec in Zero;split;[exact Zero|].
   destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prepare_prelude"[]s)as[[values prepared]|error]eqn:Call;
   cbn[bind]in Run;[|discriminate].
   exists values,prepared;exact(conj eq_refl Run).
 - injection Run as Signal Final;subst signal;exfalso;apply Accepted;reflexivity.
Qed.
Print Assumptions checker_after_frontend_success.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerEntryAfterFrontend.v').write_text(text)
 print('Generated actual frontend rejection guard and successful preparation call.')
if __name__=='__main__':main()
