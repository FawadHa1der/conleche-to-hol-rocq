(** Actual region setup checks determine the finite growth model's guards. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout
  AguaLArenaMemoRehashCode AguaLArenaMemoGrowCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout
  AguaLArenaMemoRehashCode AguaLArenaMemoGrowCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowPrepare.
Definition memoGrowStart s := setLoc (setLoc (setLoc (setLoc s 3 (locals s 7))
  7 (add (locals s 7) (locals s 8))) 8 (mul (locals s 8) (W 2))) 5 (W 0).
Lemma memo_grow_start_heap s : heap (memoGrowStart s)=heap s. Proof. reflexivity. Qed.
Lemma memo_grow_start_cursor s : locals (memoGrowStart s) 3=locals s 7. Proof. reflexivity. Qed.
Lemma memo_grow_start_base s : locals (memoGrowStart s) 7=add (locals s 7) (locals s 8). Proof. reflexivity. Qed.
Lemma memo_grow_start_count s : locals (memoGrowStart s) 8=mul (locals s 8) (W 2). Proof. reflexivity. Qed.
Lemma memo_grow_start_live s : locals (memoGrowStart s) 5=W 0. Proof. reflexivity. Qed.
Lemma memo_grow_start_other s x : x<>3%nat -> x<>5%nat -> x<>7%nat -> x<>8%nat -> locals (memoGrowStart s) x=locals s x.
Proof. intros A B C D;unfold memoGrowStart;cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) A),(proj2 (Nat.eqb_neq _ _) B),(proj2 (Nat.eqb_neq _ _) C),(proj2 (Nat.eqb_neq _ _) D);reflexivity. Qed.
Local Opaque U W add mul eqb evalBin memoRehashLoop memoGrowTail.
Theorem memo_grow_prepared p k schema s r final : step p k (memoGrowBlock schema) s=Ok(r,final) ->
  eqb (mul (locals s 8) (W 2)) (W 0)=false /\
  (U (evalBin BShr (len64 (heap s) (tier0 (memoArray schema))) (W 2)) <?
    U (add (add (locals s 7) (locals s 8)) (mul (locals s 8) (W 2))))=false /\
  step p k (Seq (memoRehashLoop (memoArray schema)) (memoGrowTail schema)) (memoGrowStart s)=Ok(r,final).
Proof.
  intro Run;unfold memoGrowBlock in Run;cbn [step evalE evalC evalCmp bind setLoc heap locals Nat.eqb] in Run.
  change (evalBin BMul (locals s 8) (W 2)) with (mul (locals s 8) (W 2)) in Run.
  destruct (eqb (mul (locals s 8) (W 2)) (W 0)) eqn:Zero;cbn [step evalE bind setLoc heap locals Nat.eqb] in Run;[discriminate|].
  change (evalBin BAdd (evalBin BAdd (locals s 7) (locals s 8)) (mul (locals s 8) (W 2)))
    with (add (add (locals s 7) (locals s 8)) (mul (locals s 8) (W 2))) in Run.
  destruct (U (evalBin BShr (len64 (heap s) (tier0 (memoArray schema))) (W 2)) <?
    U (add (add (locals s 7) (locals s 8)) (mul (locals s 8) (W 2)))) eqn:Capacity;
    cbn [step evalE bind] in Run;[discriminate|].
  split;[reflexivity|split;[reflexivity|exact Run]].
Qed.
Print Assumptions memo_grow_prepared.
End AguaLArenaMemoGrowPrepare.
