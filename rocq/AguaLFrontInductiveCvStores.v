(** Successful original constant-value stores have exactly the recorded
    memory update, retaining caller locals and checked-store failures. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLRestoreStep
 AguaLFrontInductivePermanentWords AguaLFrontInductiveCvCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLRestoreStep
 AguaLFrontInductivePermanentWords AguaLFrontInductiveCvCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCvStores.
Local Opaque U W add set64 bound.
Theorem ind_cv_stores p k s ls returned final:
 restoreStep p k indCvStores s ls=Ok(returned,final)->
 returned=[W 0]/\final=State(permanentWords(heap s)(ls 0%nat)0
 [ls 4%nat;add(ls 6%nat)(W 1);ls 7%nat;ls 5%nat])(locals s).
Proof.
 intro Run;unfold restoreStep,indCvStores in Run;cbn[step evalE evalBin evalArgs bind heap locals setHeap]in Run.
 repeat match type of Run with context[if ?b then _ else _]=>destruct b eqn:?;cbn[bind heap locals setHeap evalE evalBin evalArgs step]in Run;try discriminate end.
 injection Run as <- <-;split;reflexivity.
Qed.
End AguaLFrontInductiveCvStores.
Print Assumptions AguaLFrontInductiveCvStores.ind_cv_stores.
