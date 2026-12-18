(** Decoding a *syntactic* tag. All search is over a countable type.
    The extra decidability premise may be supplied by a primitive model
    with informative excluded middle. It is not a field of SetTheory. *)
From Stdlib Require Import List String Ascii NArith Lia Arith.Cantor
  Logic.ConstructiveEpsilon.
From LeanPort Require Import Syntax SemanticModel.
From ConLeche Require Import SetTheory.
From Joint Require Import NestCodes.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint asNat (t : Tag) :=
  match t with Z => 0 | P _ r => S (asNat r) end.

Lemma asNat_round n : asNat (num n) = n.
Proof. induction n; cbn; congruence. Qed.

Fixpoint asString (t : Tag) :=
  match t with
  | Z => EmptyString
  | P l r => String (ascii_of_nat (asNat l)) (asString r)
  end.

Lemma asString_round s : asString (letters s) = s.
Proof.
  induction s; [reflexivity|].
  cbn [asString letters]. now rewrite asNat_round, ascii_nat_embedding, IHs.
Qed.

Fixpoint asName (t : Tag) :=
  match t with
  | P Z (P x y) => NameStr (asName x) (asString y)
  | P _ (P x y) => NameNum (asName x) (N.of_nat (asNat y))
  | _ => NameAnon
  end.

Lemma asName_round n : asName (ident n) = n.
Proof.
  induction n; [reflexivity| |]; cbn [asName ident].
  - now rewrite IHn, asString_round.
  - now rewrite IHn, asNat_round, N2Nat.id.
Qed.

Fixpoint asLevel (t : Tag) :=
  match t with
  | P a b =>
    match asNat a with
    | 0 => VLSucc (asLevel b)
    | 1 => match b with P x y => VLMax (asLevel x) (asLevel y) | _ => VLZero end
    | 2 => match b with P x y => VLIMax (asLevel x) (asLevel y) | _ => VLZero end
    | _ => VLParam (asNat b)
    end
  | Z => VLZero
  end.

Lemma asLevel_round l : asLevel (levelTag l) = l.
Proof.
  induction l; cbn [asLevel levelTag num asNat]; try congruence.
  now rewrite asNat_round.
Qed.

Fixpoint asLevels (t : Tag) :=
  match t with Z => [] | P x y => asLevel x :: asLevels y end.

Lemma asLevels_round ls : asLevels (levelsTag ls) = ls.
Proof. induction ls; [reflexivity|]. cbn [asLevels levelsTag]. now rewrite asLevel_round, IHls. Qed.

Fixpoint asExpr (t : Tag) :=
  match t with
  | P a b =>
    match asNat a with
    | 0 => VBVar (asNat b)
    | 1 => VSort (asLevel b)
    | n => match b with
           | P x y =>
             match n with
             | 2 => VConst (asName x) (asLevels y)
             | 3 => VApp (asExpr x) (asExpr y)
             | 4 => VLam (asExpr x) (asExpr y)
             | _ => VForallE (asExpr x) (asExpr y)
             end
           | _ => VSort VLZero
           end
    end
  | Z => VSort VLZero
  end.

Lemma asExpr_round t : asExpr (exprTag t) = t.
Proof.
  induction t; cbn [asExpr exprTag num asNat]; try congruence.
  - now rewrite asNat_round.
  - now rewrite asLevel_round.
  - now rewrite asName_round, asLevels_round.
Qed.

Fixpoint rank (t : Tag) : nat :=
  match t with Z => 0 | P a b => S (Cantor.to_nat (rank a, rank b)) end.

Fixpoint unrank (fuel n : nat) : Tag :=
  match fuel, n with
  | S f, S m => let '(x,y) := Cantor.of_nat m in P (unrank f x) (unrank f y)
  | _, _ => Z
  end.

Lemma unrank_round t f : rank t <= f -> unrank f (rank t) = t.
Proof.
  revert f. induction t as [|a ia b ib]; intros [|f] h; try reflexivity.
  - discriminate || inversion h.
  - cbn [rank] in *. cbn [unrank]. rewrite Cantor.cancel_of_to.
    pose proof (Cantor.to_nat_non_decreasing (rank a) (rank b)).
    f_equal; [apply ia|apply ib]; lia.
Qed.

Definition indexExpr t := rank (exprTag t).
Definition exprAt n := asExpr (unrank n n).

Lemma exprAt_indexExpr t : exprAt (indexExpr t) = t.
Proof. unfold exprAt, indexExpr. now rewrite unrank_round, asExpr_round. Qed.

Section Search.
Context {V : Type} `{ST : SetTheory V}.
Variable dec : forall P : Prop, {P} + {~ P}.

Definition unquoteExpr (v : V) : VExpr :=
  match dec (exists t, quoteExpr t = v) with
  | left h =>
    proj1_sig (constructive_indefinite_ground_description VExpr
      indexExpr exprAt exprAt_indexExpr (fun t => quoteExpr t = v)
      (fun _ => dec _) h)
  | right _ => VSort VLZero
  end.

Theorem unquoteExpr_quoteExpr t : unquoteExpr (quoteExpr t) = t.
Proof.
  unfold unquoteExpr. destruct (dec _) as [h|h].
  - apply quoteExpr_inj. apply proj2_sig.
  - exfalso. apply h. now exists t.
Qed.

End Search.

Print Assumptions exprAt_indexExpr.
Print Assumptions unquoteExpr_quoteExpr.
