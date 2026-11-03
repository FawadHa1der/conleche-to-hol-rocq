(** Decidable equality for exact declaration pins and stored metadata. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax.
Definition name_eq_dec : forall a b : Name, {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec; apply list_eq_dec; apply Nat.eq_dec. Defined.
Definition level_eq_dec : forall a b : Level, {a = b} + {a <> b}.
Proof. decide equality; apply name_eq_dec. Defined.
Definition literal_eq_dec : forall a b : Literal, {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec; apply list_eq_dec; apply Nat.eq_dec. Defined.
Definition expr_eq_dec : forall a b : Expr, {a = b} + {a <> b}.
Proof.
  decide equality; try apply Nat.eq_dec; try apply name_eq_dec; try apply level_eq_dec;
    try apply literal_eq_dec; apply list_eq_dec; apply level_eq_dec.
Defined.
Definition cv_eq_dec : forall a b : ConstantVal, {a = b} + {a <> b}.
Proof. decide equality; try apply expr_eq_dec; try apply name_eq_dec; apply list_eq_dec; apply name_eq_dec. Defined.
Definition hint_eq_dec : forall a b : ReducibilityHint, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition caps_eq_dec : forall a b : IndCaps, {a = b} + {a <> b}.
Proof.
  decide equality; try apply Bool.bool_dec; try apply Nat.eq_dec; try apply name_eq_dec;
    try (apply list_eq_dec; apply name_eq_dec).
  decide equality; apply list_eq_dec; apply name_eq_dec.
Defined.
Definition fire_eq_dec : forall a b : RecRuleFire, {a = b} + {a <> b}.
Proof. decide equality; apply list_eq_dec; [apply expr_eq_dec|apply level_eq_dec]. Defined.
Definition rule_eq_dec : forall a b : RecRule, {a = b} + {a <> b}.
Proof. decide equality; auto using Bool.bool_dec, Nat.eq_dec, name_eq_dec, fire_eq_dec, expr_eq_dec. Defined.
Definition ci_eq_dec : forall a b : ConstantInfo, {a = b} + {a <> b}.
Proof.
  decide equality; auto using cv_eq_dec, hint_eq_dec, expr_eq_dec, caps_eq_dec, Nat.eq_dec.
  apply list_eq_dec; apply rule_eq_dec.
Defined.
Definition ci_eqb a b := if ci_eq_dec a b then true else false.
Lemma ci_eqb_true : forall a b, ci_eqb a b = true <-> a = b.
Proof. intros; unfold ci_eqb; destruct (ci_eq_dec a b); intuition discriminate. Qed.
