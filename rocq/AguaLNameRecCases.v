(** All actual name-tag branches preserve memory and agree with the
    physical string-prefix computation; anonymous/numeric names do not match. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaNameGraph AguaLArenaNameRecProjection
 AguaLExprViewCode AguaLNameRecPrefixCode AguaLNameRecString.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaNameGraph AguaLArenaNameRecProjection
 AguaLExprViewCode AguaLNameRecPrefixCode AguaLNameRecString.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNameRecCases.
Local Opaque U W add eqb ld64 nameRecString.
Theorem name_rec_cases p k s node signal final:locals s 1=W(nameNodeTag node)->
 step p k nameRecCases s=Ok(signal,final)->heap final=heap s/\
 signal=Returned(match node with NodeStr _ _=>nameRecReply(heap s)(locals s 2)(locals s 3)|_=>[W 0;W 0]end).
Proof.
 intros Tag Run;unfold nameRecCases,exprViewCase,exprViewCheck in Run.
 cbn[step evalC evalCmp evalE evalBin evalArgs bind]in Run;rewrite Tag in Run.
 destruct node;cbn[nameNodeTag]in Run;
 try(rewrite X64Words.eqb_refl in Run);try(change(eqb(W 1)(W 0))with false in Run);
 try(change(eqb(W 2)(W 0))with false in Run);cbn[negb bind]in Run.
 - destruct(ld64(heap s)(tier0 1)(add(W 34)(locals s 2)))as[count|error];cbn[negb bind]in Run;[|discriminate].
   destruct(U count<=?U(locals s 3));cbn[negb bind]in Run;[discriminate|].
   injection Run as Signal Final;subst signal final;split;reflexivity.
 - rewrite Tag in Run;cbn[nameNodeTag]in Run;change(eqb(W 1)(W 2))with false in Run;cbn[negb bind]in Run.
   rewrite Tag in Run;cbn[nameNodeTag]in Run;rewrite X64Words.eqb_refl in Run;cbn[negb bind]in Run.
   exact(name_rec_string p k s signal final Run).
 - rewrite Tag in Run;cbn[nameNodeTag]in Run;rewrite X64Words.eqb_refl in Run;cbn[negb bind]in Run.
   destruct(ld64(heap s)(tier0 1)(add(W 38)(locals s 2)))as[count|error];cbn[negb bind]in Run;[|discriminate].
   destruct(U count<=?U(locals s 3));cbn[negb bind]in Run;[discriminate|].
   injection Run as Signal Final;subst signal final;split;reflexivity.
Qed.
End AguaLNameRecCases.
Print Assumptions AguaLNameRecCases.name_rec_cases.
