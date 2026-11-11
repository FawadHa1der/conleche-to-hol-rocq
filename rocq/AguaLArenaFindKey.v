(** Successful key comparisons and hit returns of the actual find loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindKey.
Theorem find_key_success sa s b : evalC (findKey sa) s=Ok b -> exists key,
  getZ (words (heap s) (tierA sa (locals s 0))) (U (add (locals s 9) (W 1)))=Some key /\
  b=eqb key (locals s 7).
Proof.
  unfold findKey; cbn [evalC evalE evalCmp evalBin bind]; fold add.
  unfold ld64,checked; destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (add (locals s 9) (W 1))))
    as [key|] eqn:Read; cbn [bind]; intro Run; [|discriminate].
  inversion Run; subst b; exists key; split; reflexivity.
Qed.
Theorem find_hit p k s : step p k findHit s=
  Ok (Returned [W 1;sub (locals s 5) (W 1);locals s 3;locals s 4],s).
Proof. reflexivity. Qed.
Theorem load_state_heap s raw : heap (loadState s raw)=heap s. Proof. reflexivity. Qed.
Theorem load_state_value s raw : locals (loadState s raw) 5=raw. Proof. reflexivity. Qed.
Theorem load_state_address s raw : locals (loadState s raw) 9=loadAddress s. Proof. reflexivity. Qed.
Theorem load_state_other s raw x : x<>5%nat -> x<>9%nat -> locals (loadState s raw) x=locals s x.
Proof. intros X Y; unfold loadState; cbn [setLoc locals]; rewrite (proj2 (PeanoNat.Nat.eqb_neq _ _) X),(proj2 (PeanoNat.Nat.eqb_neq _ _) Y); reflexivity. Qed.
Print Assumptions find_key_success.
End AguaLArenaFindKey.
