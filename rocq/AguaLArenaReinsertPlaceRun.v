(** Checked execution of every actual reinsertion placement branch. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaGrowUpModel AguaLArenaGrowUpStep AguaLArenaGrowPlaceCode AguaLArenaGrowSweepModel
  AguaLArenaReinsertPlaceCode AguaLArenaReinsertPlaceModel.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowUpModel AguaLArenaGrowUpStep
  AguaLArenaGrowPlaceCode AguaLArenaGrowSweepModel AguaLArenaReinsertPlaceCode AguaLArenaReinsertPlaceModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertPlaceRun.
Definition PlacementFrame s t := forall j,j<>6%nat -> j<>7%nat -> j<>9%nat -> locals t j=locals s j.
Local Opaque U W add mul.
Theorem reinsert_place_success p k sa s r t : step p k (reinsertPlace sa) s=Ok (r,t) ->
  r=Normal /\ (heap t,locals t 9)=reinsertPlacementAt sa s /\ PlacementFrame s t.
Proof.
  intro Run; unfold reinsertPlace in Run; cbn [step evalC evalE evalCmp evalBin growSlotAddress bind] in Run.
  unfold reinsertPlacementAt,reinsertPlacement; destruct (eqb (locals s 12) (locals s 3)) eqn:Same; cbn [bind] in Run.
  - destruct (bound (add (locals s 5) (mul (locals s 3) (W 2))) (words (heap s) (tierA sa (locals s 0)))) eqn:Bound;
      cbn [bind] in Run; [|discriminate].
    injection Run as Signal State; subst r t; split; [reflexivity|]; split; [reflexivity|].
    unfold PlacementFrame; intros j Nb X V; cbn [setLoc setHeap locals]; rewrite (proj2 (Nat.eqb_neq j 9) V); reflexivity.
  - unfold ld64,checked in Run.
    destruct (getZ (words (heap s) (tierA sa (locals s 0)))
      (U (add (locals s 5) (mul (locals s 12) (W 2))))) as [old|] eqn:Old;
      cbn [bind setLoc heap locals Nat.eqb] in Run; [|discriminate].
    destruct (getZ (words (heap s) (tierA sa (locals s 0)))
      (U (add (add (locals s 5) (mul (locals s 12) (W 2))) (W 1)))) as [key|] eqn:Key;
      cbn [bind setLoc heap locals Nat.eqb] in Run; [|discriminate].
    unfold upRead,sweepKey,readWord,getD; rewrite Old,Key.
    repeat match type of Run with bind (if bound ?i ?xs then _ else _) _=_ =>
      destruct (bound i xs) eqn:?; cbn [bind setHeap setLoc heap locals Nat.eqb] in Run; try discriminate end.
    rewrite mark_unsigned in Run; destruct (halfModulus<=?U old) eqn:Marked; cbn [bind] in Run.
    all: repeat match type of Run with bind (if bound ?i ?xs then _ else _) _=_ =>
        destruct (bound i xs) eqn:?; cbn [bind setHeap setLoc heap locals Nat.eqb] in Run; try discriminate end.
    all: injection Run as Signal State; subst r t; split; [reflexivity|]; split; [reflexivity|];
      unfold PlacementFrame; intros j Nb X V; cbn [setLoc setHeap locals];
      rewrite (proj2 (Nat.eqb_neq j 9) V),(proj2 (Nat.eqb_neq j 7) X),(proj2 (Nat.eqb_neq j 6) Nb); reflexivity.
Qed.
Print Assumptions reinsert_place_success.
End AguaLArenaReinsertPlaceRun.
