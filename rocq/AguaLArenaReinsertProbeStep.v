(** Successful short-circuit guard reads and the actual budget-checked
    wrapped cursor/count update of the reinsertion probe. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaGrowUpModel AguaLArenaGrowUpStep AguaLArenaGrowPlaceCode
  AguaLArenaReinsertProbeModel AguaLArenaReinsertProbeCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaGrowUpModel AguaLArenaGrowUpStep AguaLArenaGrowPlaceCode
  AguaLArenaReinsertProbeModel AguaLArenaReinsertProbeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertProbeStep.
Local Opaque U W add mul.
Theorem reinsert_guard_value sa s b : evalC (reinsertProbeGuard sa) s=Ok b ->
  b=reinsertContinue (heap s) (tierA sa (locals s 0)) (locals s 5) (locals s 3) (locals s 14) (locals s 12).
Proof.
  cbn [reinsertProbeGuard evalC evalE evalCmp growSlotAddress evalBin bind];
    destruct (eqb (locals s 12) (locals s 3)) eqn:Same; cbn [bind].
  - intro Run; injection Run as <-; unfold reinsertContinue; rewrite Same; reflexivity.
  - unfold ld64,checked; destruct (getZ (words (heap s) (tierA sa (locals s 0)))
      (U (add (locals s 5) (mul (locals s 12) (W 2))))) as [value|] eqn:Read;
      cbn [bind]; [|discriminate].
    rewrite mark_unsigned; destruct (U (locals s 14)<?U value) eqn:Live; cbn [bind];
      intro Run; injection Run as <-; unfold reinsertContinue,upRead,readWord,getD;
      rewrite Same,Read,Live; reflexivity.
Qed.
Theorem reinsert_body_success p k s r t : step p k reinsertProbeBody s=Ok (r,t) ->
  U (locals s 13)<U (locals s 1) /\ r=Normal /\ t=reinsertAdvanceState s.
Proof.
  cbn [reinsertProbeBody reinsertAdvance step evalC evalE evalCmp evalBin bind].
  destruct (U (locals s 1)<=?U (locals s 13)) eqn:Budget; cbn [bind]; [discriminate|].
  intro Run; injection Run as Signal State; apply Z.leb_gt in Budget; split; [exact Budget|]; split; symmetry; assumption.
Qed.
Theorem reinsert_advance_other s j : j<>12%nat -> j<>13%nat ->
  locals (reinsertAdvanceState s) j=locals s j.
Proof.
  intros Cursor Count; cbn [reinsertAdvanceState setLoc locals];
    rewrite (proj2 (Nat.eqb_neq j 13) Count),(proj2 (Nat.eqb_neq j 12) Cursor); reflexivity.
Qed.
Print Assumptions reinsert_body_success.
End AguaLArenaReinsertProbeStep.
