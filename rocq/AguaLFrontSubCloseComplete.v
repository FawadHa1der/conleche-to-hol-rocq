(** Both required-mask failures and the successful close return directly. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSubRecordCode AguaLFrontSubRecordClose.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSubRecordCode AguaLFrontSubRecordClose.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubCloseComplete.
Local Opaque word byte U W eqb add evalBin.
Theorem sub_close_complete p call s:
 step p call subRecordClose s=Ok(Returned(subCloseValue s),s).
Proof.
 unfold subRecordClose,subCloseValue;cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(locals s 4%nat)(W 0))), (negb(eqb(locals s 5%nat)(W 0)));
 cbn[andb bind];try(rewrite sub_record_fail;reflexivity).
 all:cbn[step evalC evalE evalCmp bind];
 destruct(negb(eqb(evalBin BAnd(locals s 5%nat)(locals s 2%nat))(locals s 2%nat)));
 cbn[bind];try(rewrite sub_record_fail;reflexivity);reflexivity.
Qed.
End AguaLFrontSubCloseComplete.
Print Assumptions AguaLFrontSubCloseComplete.sub_close_complete.
