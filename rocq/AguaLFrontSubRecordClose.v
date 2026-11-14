(** Exact record closing checks: comma state, required-field mask and the
    five-word result, preserving the complete state on every return. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSubRecordCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSubRecordCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordClose.
Definition subRecordError:=[W 0;W 0;W 0;W 0;W 0].
Definition subCloseValue s:=
 if negb(eqb(locals s 4%nat)(W 0))&&negb(eqb(locals s 5%nat)(W 0))then subRecordError else
 if negb(eqb(evalBin BAnd(locals s 5%nat)(locals s 2%nat))(locals s 2%nat))then subRecordError else
 [add(locals s 11%nat)(W 1);locals s 6%nat;locals s 7%nat;locals s 8%nat;locals s 9%nat].
Local Opaque word byte U W B UB add eqb evalBin.
Lemma sub_record_fail p call s:step p call subRecordFail s=Ok(Returned subRecordError,s).
Proof. reflexivity. Qed.
Theorem sub_record_close p call s q t:step p call subRecordClose s=Ok(q,t) ->
 q=Returned(subCloseValue s) /\ t=s.
Proof.
 unfold subRecordClose,subCloseValue;cbn[step evalC evalE evalCmp bind];
 destruct(negb(eqb(locals s 4%nat)(W 0))),(negb(eqb(locals s 5%nat)(W 0)));
 cbn[andb bind];try rewrite sub_record_fail;cbn[bind];intro Run;try(inversion Run;subst;split;reflexivity).
 all:cbn[step evalC evalE evalCmp bind]in Run;
 destruct(negb(eqb(evalBin BAnd(locals s 5%nat)(locals s 2%nat))(locals s 2%nat)));
 cbn[bind]in Run;try rewrite sub_record_fail in Run;
 cbn[step evalArgs evalE bind]in Run;
 change(evalBin BAdd(locals s 11%nat)(W 1))with(add(locals s 11%nat)(W 1))in Run;
 inversion Run;subst;split;reflexivity.
Qed.
End AguaLFrontSubRecordClose.
Print Assumptions AguaLFrontSubRecordClose.sub_record_close.
