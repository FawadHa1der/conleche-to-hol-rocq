(** Exact first-two payload stores and counter/cursor assignments of the
    actual rec_nat_list reader. Counter arithmetic remains machine-word arithmetic. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontRecNatCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontRecNatCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecNatSave.
Local Opaque word byte U W add eqb.
Theorem rec_nat_save p call s:step p call recNatSave s=Ok(Normal,recNatSaved s).
Proof.
 unfold recNatSave,recNatSaved;cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 1%nat)(W 0));cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb].
 all:destruct(eqb(locals s 1%nat)(W 1));cbn[step evalE evalBin bind setLoc locals Nat.eqb];reflexivity.
Qed.
Theorem rec_nat_saved_frame s:
 heap(recNatSaved s)=heap s /\locals(recNatSaved s)0%nat=locals s 5%nat.
Proof.
 unfold recNatSaved;destruct(eqb(locals s 1%nat)(W 0));cbn[setLoc locals Nat.eqb];
 destruct(eqb(locals s 1%nat)(W 1));split;reflexivity.
Qed.
End AguaLFrontRecNatSave.
Print Assumptions AguaLFrontRecNatSave.rec_nat_save.
