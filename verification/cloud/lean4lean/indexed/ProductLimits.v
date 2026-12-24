(** What is lost at Prop, and what is recovered at Type.
    The counterexample concerns completeness of a graph method. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StrengthClosed Spectrum ConstantGraph
  MultiDecl FlexDecl SharedDecl ProductCode ProductShape.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition prop := VSort VLZero.
Definition test u A := VForallE (VSort u) (VForallE A (VBVar 1)).
Definition self u := test u (VBVar 0).
Definition fromProp u := test u prop.

Lemma typed E u : vlevel_wf 0 u ->
  VIsType E 0 [] (self u) /\ VIsType E 0 [] (fromProp u).
Proof.
  intro w. split;eexists;refine (VHasType_forallE (VHasType_sort E 0 [] u w)
    (VHasType_forallE _ _)).
  - exact (@VDF_bvar E 0 _ _ _ (VLookupZero (VSort u) [])).
  - exact (@VDF_bvar E 0 _ _ _ (VLookupSucc (VBVar 0) (VLookupZero (VSort u) []))).
  - exact (VHasType_sort E 0 _ VLZero I).
  - exact (@VDF_bvar E 0 _ _ _ (VLookupSucc prop (VLookupZero (VSort u) []))).
Qed.

Lemma lost sorts c s A z : Graph.thin sorts VLZero ->
  ~ ConstantGraph.denote sorts c s (test VLZero A) z.
Proof.
  intro thin. destruct z as [|[|t|F x]|F t];try exact (fun bad => bad).
  intros [_ h]. destruct x as [|v|G t];try exact h.
  destruct h as [_ out].
  set (X := C (sorts VLZero) F).
  assert (full : El X (D X)) by (split;[apply sub_refl|intros i j _ m _;exact m]).
  assert (none : El X (fun _ => False)) by (split;[intros t' b;exact (False_ind _ b)|intros i j b;contradiction]).
  exact (proj1 (thin X _ _ (C_el _ _) full none t) out).
Qed.

Theorem blind sorts c s : Graph.Hierarchy sorts ->
  eqv (ConstantGraph.denote sorts c s (self VLZero))
      (ConstantGraph.denote sorts c s (fromProp VLZero)).
Proof.
  intros h z. split;intro b;exfalso.
  - exact (@lost sorts c s (VBVar 0) z (Graph.irrelevant h) b).
  - exact (@lost sorts c s prop z (Graph.irrelevant h) b).
Qed.

(** These two closed types are separated in every injective theory.
    Substitute bottom for the first bound variable after cancellation. *)
Theorem distinct E : VEnvWF E -> DefEqInjectivity E ->
  ~ cast_path E 0 [] (self VLZero) (fromProp VLZero).
Proof.
  intros wf inj path.
  destruct (proj1 (injectivity_iff_constant wf) inj) as [_ [pi [apart _]]].
  pose proof (@cast_to_sorted E 0 [] _ _ wf (strat_probe_of_pi pi) I path) as eq.
  pose proof (proj2 (@pi 0 [] _ _ _ _ I eq)) as body.
  assert (ctx : VCtxWF E 0 [prop]).
  { split;[exact I|exists (VLSucc VLZero);exact (VHasType_sort E 0 [] VLZero I)]. }
  destruct (proj1 (@pi 0 [prop] _ _ _ _ ctx body)) as [v e].
  pose proof (VIsDefEq_inst0 (VEnvWF_closed wf) e (strat_bottom_typed E 0 [])) as h.
  exact (@apart 0 [] VLZero (VSort VLZero) (VBVar 0) I
    (ex_intro _ v (VDF_symm h))).
Qed.

Theorem positive J K rs W u :
  valid J K rs -> ~ at_number (world J K rs) 1 ->
  (forall ls, 1 <= vlevel_eval ls u) ->
  ~ cast_path (world J K rs) W [] (self u) (fromProp u).
Proof.
  intros ok no large path.
  assert (left : tree [] (self u)).
  { constructor;[constructor|]. constructor;constructor; exists (VSort u);auto. }
  assert (right : tree [] (fromProp u)).
  { constructor;[constructor|]. constructor;[constructor|]. constructor;exists (VSort u);auto. }
  pose proof (structure ok no left right path) as h.
  inversion h;subst. match goal with e:same (VForallE _ _) (VForallE _ _) |- _ => inversion e end.
  unfold prop in *. match goal with e:same (VBVar 0) (VSort _) |- _ => inversion e end.
Qed.

Print Assumptions typed.
Print Assumptions lost.
Print Assumptions blind.
Print Assumptions distinct.
Print Assumptions positive.
