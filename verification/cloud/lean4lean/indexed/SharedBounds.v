(** Graph countermodels. A missed numerical cut blocks everything
    above it. Without a gap all fixed inputs have fixed outputs, so
    the eventual hierarchy can still observe an open selector. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded StratClosed Eventual ConstantGraph
  PromoteGraph LimitDecl FibreSound FibreBound MultiDecl MultiMark FlexDecl
  SharedDecl SharedGraph SharedLevel SharedSearch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma fixed_below u k : (forall xs, vlevel_eval xs u <= k) ->
  exists i, ceiling u = Some i.
Proof.
  intro h. destruct (ceiling u) eqn:c; [eauto|].
  apply ceiling_none in c. destruct (c (S k)) as [xs t]. specialize (h xs). lia.
Qed.

Lemma bounded_track u v : (forall xs, ~ gap u v xs) -> follows Eventual.L u v.
Proof.
  intros no us. unfold Eventual.L.
  destruct (classify (vlevel_inst us u)) as [k|k] eqn:c; [right|left; apply high_input].
  assert (t : ceiling (vlevel_inst us u) = Some k) by (now rewrite ceiling_classify,c).
  apply ceiling_some in t.
  assert (b : forall xs, vlevel_eval xs (vlevel_inst us v) <= k + depth v).
  { intro xs. specialize (t xs). rewrite strat_numeral_eval,vlevel_inst_eval in t.
    rewrite vlevel_inst_eval. specialize (no (map (vlevel_eval xs) us)). unfold gap in no. lia. }
  destruct (fixed_below b) as [i e]. rewrite ceiling_classify in e.
  intros A x y. unfold Eventual.L. destruct (classify (vlevel_inst us v)); [apply u_thin; cbn [rank]; lia|discriminate].
Qed.

Section Bounds.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma barrier b : ~ crosses J rs b -> forall j, at_number E j -> j <= b.
Proof.
  intros no j hit. destruct (Nat.lt_ge_cases b j) as [gt|le]; [|exact le].
  exfalso. refine (@separate (cut b) J K rs ok (cut_sem b) (cut_ext b) _
    0 (strat_numeral j) _ hit).
  - intros n v m us.
    destruct (Nat.lt_ge_cases b (vlevel_eval [] (vlevel_inst us (J n)))) as [hi|lo].
    + left. exact (observes_cut hi).
    + right. intros A x y. unfold cut. apply u_thin.
      rewrite vlevel_inst_eval in lo |- *. apply Nat.nlt_ge. intro t.
      apply no. exists n,v,(map (vlevel_eval []) us). split; [exact m|now split].
  - unfold cut. rewrite strat_numeral_eval. exact (observes_cut gt).
Qed.

Lemma trapped : ~ escapes J rs -> ~ collapsed E.
Proof.
  intros no all. refine (@separate Eventual.L J K rs ok hierarchy eventual_ext _ 1 a
    (high_input 0) (proj2 (@selector_spectrum E 1 a wf (le_n 1)) all)).
  intros n v m. apply bounded_track. intros xs t. apply no. now exists n,v,xs.
Qed.
End Bounds.

Print Assumptions fixed_below.
Print Assumptions bounded_track.
Print Assumptions barrier.
Print Assumptions trapped.
