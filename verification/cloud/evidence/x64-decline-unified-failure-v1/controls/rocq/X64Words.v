(** Finite bit strings for the scalar x64 semantics.

    Words are products of exactly 64 booleans, not unbounded integers with a
    convention about their range. Integers only occur while computing the
    result of an operation, which is then reduced modulo its word width.
    No proof-irrelevance or arithmetic axiom is used. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
Open Scope Z_scope.
Module X64Words.

Fixpoint bits (n : nat) : Type :=
  match n with O => unit | S k => (bool * bits k)%type end.
Fixpoint unsigned (n : nat) : bits n -> Z :=
  match n return bits n -> Z with
  | O => fun _ => 0
  | S k => fun p => Z.b2z (fst p) + 2 * unsigned k (snd p)
  end.
Fixpoint ofZ (n : nat) (x : Z) : bits n :=
  match n return bits n with
  | O => tt
  | S k => (Z.odd x, ofZ k (x / 2))
  end.
Fixpoint modulus (n : nat) : Z :=
  match n with O => 1 | S k => 2 * modulus k end.

Lemma modulus_pos n : 0 < modulus n.
Proof. induction n; [cbn; lia|change (0 < 2 * modulus n); lia]. Qed.
Lemma modulus_pow n : modulus n = 2 ^ Z.of_nat n.
Proof.
  induction n; [reflexivity|].
  change (2 * modulus n = 2 ^ Z.of_nat (Datatypes.S n)).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. now rewrite IHn.
Qed.
Lemma unsigned_range n (x : bits n) : 0 <= unsigned n x < modulus n.
Proof.
  revert x. induction n; intro x; [cbn; lia|]. destruct x as [b x].
  change (0 <= Z.b2z b + 2 * unsigned n x < 2 * modulus n).
  specialize (IHn x). destruct b; cbn [Z.b2z]; lia.
Qed.
Lemma unsigned_ofZ n x : unsigned n (ofZ n x) = x mod modulus n.
Proof.
  revert x. induction n; intro x; [cbn; symmetry; apply Z.mod_1_r|].
  change (Z.b2z (Z.odd x) + 2 * unsigned n (ofZ n (x/2)) = x mod (2 * modulus n)).
  rewrite IHn, Z.rem_mul_r by (pose proof (modulus_pos n); lia).
  rewrite Zmod_odd. destruct (Z.odd x); reflexivity.
Qed.
Lemma unsigned_injective n (x y : bits n) : unsigned n x = unsigned n y -> x = y.
Proof.
  revert x y. induction n; intros x y H.
  - destruct x,y; reflexivity.
  - destruct x as [b x], y as [c y].
    change (Z.b2z b + 2 * unsigned n x = Z.b2z c + 2 * unsigned n y) in H.
    destruct b,c; cbn [Z.b2z] in H; try lia; f_equal; apply IHn; lia.
Qed.
Lemma ofZ_unsigned n (x : bits n) : ofZ n (unsigned n x) = x.
Proof.
  apply unsigned_injective. rewrite unsigned_ofZ, Z.mod_small; auto.
  apply unsigned_range.
Qed.
Lemma ofZ_mod n x : ofZ n (x mod modulus n) = ofZ n x.
Proof.
  apply unsigned_injective. rewrite !unsigned_ofZ, Z.mod_mod; auto.
  pose proof (modulus_pos n); lia.
Qed.

Definition word := bits 64.
Definition byte := bits 8.
Definition W (x : Z) : word := ofZ 64 x.
Definition U (x : word) : Z := unsigned 64 x.
Definition B (x : Z) : byte := ofZ 8 x.
Definition UB (x : byte) : Z := unsigned 8 x.
Definition wordModulus : Z := 18446744073709551616.
Definition halfModulus : Z := 9223372036854775808.
Definition S (x : word) : Z :=
  if U x <? halfModulus then U x else U x - wordModulus.
Definition add (x y : word) := W (U x + U y).
Definition sub (x y : word) := W (U x - U y).
Definition mul (x y : word) := W (U x * U y).
Definition eqb (x y : word) := Z.eqb (U x) (U y).
Definition msb (x : word) := Z.testbit (U x) 63.

Lemma U_W x : U (W x) = x mod wordModulus.
Proof. apply unsigned_ofZ. Qed.
Lemma U_range x : 0 <= U x < wordModulus.
Proof. apply unsigned_range. Qed.
Lemma UB_B x : UB (B x) = x mod 256.
Proof. apply unsigned_ofZ. Qed.
Lemma UB_range x : 0 <= UB x < 256.
Proof. apply unsigned_range. Qed.
Lemma W_U x : W (U x) = x.
Proof. apply ofZ_unsigned. Qed.
Lemma U_injective x y : U x = U y -> x = y.
Proof. apply unsigned_injective. Qed.
Lemma eqb_spec x y : eqb x y = true <-> x = y.
Proof. unfold eqb. rewrite Z.eqb_eq. split; [apply U_injective|congruence]. Qed.
Lemma eqb_refl x : eqb x x = true.
Proof. apply eqb_spec; reflexivity. Qed.
Lemma eqb_false x y : eqb x y = false <-> x <> y.
Proof. rewrite <- Bool.not_true_iff_false, eqb_spec. reflexivity. Qed.
Lemma S_range x : -halfModulus <= S x < halfModulus.
Proof.
  unfold S. pose proof (U_range x). unfold wordModulus,halfModulus in *.
  destruct (U x <? 9223372036854775808) eqn:E;
    [apply Z.ltb_lt in E|apply Z.ltb_ge in E]; lia.
Qed.
Lemma add_unsigned x y : U (add x y) = (U x + U y) mod wordModulus.
Proof. apply U_W. Qed.
Lemma sub_unsigned x y : U (sub x y) = (U x - U y) mod wordModulus.
Proof. apply U_W. Qed.
Lemma mul_unsigned x y : U (mul x y) = (U x * U y) mod wordModulus.
Proof. apply U_W. Qed.
Lemma W_add_mod x y : W (x mod wordModulus + y) = W (x + y).
Proof.
  apply U_injective. rewrite !U_W.
  rewrite Z.add_mod, (Z.add_mod x y) by discriminate.
  now rewrite Z.mod_mod by discriminate.
Qed.
Lemma add_zero x : add x (W 0) = x.
Proof. unfold add. rewrite U_W. change (W (U x + 0) = x). rewrite Z.add_0_r. apply W_U. Qed.
Lemma add_assoc x y z : add (add x y) z = add x (add y z).
Proof.
  unfold add. rewrite !U_W. apply U_injective. rewrite !U_W.
  rewrite Z.add_mod, (Z.add_mod (U x) ((U y + U z) mod wordModulus)),
    Z.mod_mod, Z.mod_mod by discriminate.
  rewrite <- Z.add_mod, <- Z.add_mod by discriminate.
  now rewrite Z.add_assoc.
Qed.

Example word_wraps_at_64_bits : add (W (wordModulus - 1)) (W 1) = W 0.
Proof. apply U_injective; vm_compute; reflexivity. Qed.
Example word_subtracts_modulo : sub (W 0) (W 1) = W (wordModulus - 1).
Proof. apply U_injective; vm_compute; reflexivity. Qed.
Example signed_negative_one : S (W (-1)) = -1.
Proof. vm_compute; reflexivity. Qed.
End X64Words.
