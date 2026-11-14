(** Natural observations of the actual finite-word key classifier. Offsets
    remain modular here; source no-wrap facts are discharged separately. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyWords.
Definition keyRead m index k := Z.to_nat (U (W (UB (getD (B 0) (bytes m 243)
 (U (add index (W (Z.of_nat (k+2))))))))).
Local Opaque word byte U W B UB add.
Lemma word_eq_natural value n : 0<=n<wordModulus ->
 eqb value (W n)=Nat.eqb (Z.to_nat(U value)) (Z.to_nat n).
Proof.
 intro Bound;unfold eqb;rewrite word_constant_value by exact Bound.
 destruct(Z.eqb(U value)n)eqn:Z,(Nat.eqb(Z.to_nat(U value))(Z.to_nat n))eqn:N;try reflexivity;
 apply Z.eqb_eq in Z||apply Z.eqb_neq in Z;apply Nat.eqb_eq in N||apply Nat.eqb_neq in N;
 pose proof(U_range value);lia.
Qed.
Lemma word_natural_constant n : 0<=n<wordModulus -> Z.to_nat(U(W n))=Z.to_nat n.
Proof. intro Bound;rewrite word_constant_value by exact Bound;reflexivity. Qed.
Lemma map_if A C (f:A->C) (b:bool) (x y:A) : f(if b then x else y)=if b then f x else f y.
Proof. destruct b;reflexivity. Qed.
Print Assumptions word_eq_natural.
End AguaLFrontKeyWords.
