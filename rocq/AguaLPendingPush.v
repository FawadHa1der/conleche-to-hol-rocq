(** The guard in pend_push aborts at 2^62. The successful path writes the
    incremented count after all three payload stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLPendingCell.
Import ListNotations X64Words X64CompilerBin AguaL AguaLPendingCell.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPush.

(** The literal declaration of AguaCheckerSourceFn1263. *)
Definition pushFunction : fundecl := FunDecl 3%nat 4%nat
  (Seq (Assign 3%nat (Ld64 1%nat (Const (W 130))))
  (Seq (Ite (Compare Ule (Const (W 4611686018427387904)) (Var 3%nat))
            (Stop (Const (W 0))) Skip)
  (Seq (St64 137%nat (Binary BMul (Const (W 3)) (Var 3%nat)) (Var 0%nat))
  (Seq (St64 137%nat
          (Binary BAdd (Binary BMul (Const (W 3)) (Var 3%nat)) (Const (W 1))) (Var 1%nat))
  (Seq (St64 137%nat
          (Binary BAdd (Binary BMul (Const (W 3)) (Var 3%nat)) (Const (W 2))) (Var 2%nat))
  (Seq (St64 1%nat (Const (W 130)) (Binary BAdd (Var 3%nat) (Const (W 1))))
       (Return [(Const (W 0))]))))))).

Local Lemma increment n :
  (U (W 4611686018427387904) <=? U n) = false -> U (add n (W 1)) <= pendingLimit.
Proof.
  intro Below. apply Z.leb_gt in Below.
  rewrite U_W, Z.mod_small in Below by (unfold wordModulus; lia).
  assert (One : U (W 1) = 1) by (rewrite U_W, Z.mod_small; unfold wordModulus; lia).
  pose proof (U_range n).
  rewrite add_unsigned, One, Z.mod_small; unfold wordModulus, pendingLimit in *; lia.
Qed.

Local Lemma read_back (xs : list word) i v n :
  checked (getZ (setZ xs i v) i) = Ok n -> n = v.
Proof.
  revert i. induction xs as [|x xs IH]; intro i; [discriminate|].
  cbn [setZ]. destruct (Z.eqb i 0) eqn:At.
  - cbn [getZ]. rewrite At. cbn [checked]. intro Read. injection Read as Same. now subst n.
  - destruct (0 <? i) eqn:Positive; cbn [getZ]; rewrite At, Positive.
    + apply IH.
    + discriminate.
Qed.

Local Opaque U W add mul.
Local Lemma written m v :
  U v <= pendingLimit -> PendingBound (set64 m (tier0 1) (W 130) v).
Proof.
  intros Small n Read.
  change (checked (getZ (setZ (words m (tier0 1)) (U (W 130)) v) (U (W 130))) = Ok n) in Read.
  rewrite (read_back _ _ _ _ Read). exact Small.
Qed.

Theorem push_success p fuel args m signal last :
  exec p fuel (body pushFunction) (State m (localsInit args)) = Ok (signal,last) ->
  PendingBound (heap last).
Proof.
  destruct fuel as [|fuel]; [discriminate|].
  intro Run. rewrite exec_unroll in Run.
  cbn [pushFunction body step evalE evalC evalCmp evalArgs evalBin heap bind] in Run.
  destruct (ld64 m (tier0 1) (W 130)) as [n|err] eqn:Count;
    cbn [bind heap locals setLoc Nat.eqb] in Run; [|discriminate].
  destruct (U (W 4611686018427387904) <=? U n) eqn:Guard;
    cbn [bind step evalE evalArgs evalBin heap locals setLoc Nat.eqb] in Run; [discriminate|].
  repeat match type of Run with
  | context [if bound ?i ?xs then _ else _] =>
      destruct (bound i xs) eqn:?;
        cbn [bind step evalE evalArgs evalBin setHeap heap locals setLoc Nat.eqb] in Run; [|discriminate]
  end.
  injection Run as Signal Final. subst signal last. cbn [setHeap heap].
  apply written, increment. exact Guard.
Qed.

Theorem push p fuel args m signal last :
  exec p fuel (body pushFunction) (State m (localsInit args)) = Ok (signal,last) ->
  PendingBound m -> PendingBound (heap last).
Proof. intros Run _. exact (push_success p fuel args m signal last Run). Qed.

Print Assumptions push.
End AguaLPendingPush.
