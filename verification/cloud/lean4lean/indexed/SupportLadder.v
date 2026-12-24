(** One missing cut on the baseline. Every nonempty proper support
    supplies a distinct alternative crossing that cut. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

Definition input d := bump d (peak d).
Definition base d := VLMax (strat_numeral d) (VLMax (input d) (gate d (VLParam d))).
Definition change w := VLMax (base (length w)) (mark w (peak (length w))).
Definition interior w := w <> repeat false (length w) /\ w <> repeat true (length w).

Lemma wf d :
  vlevel_wf (S d) (input d) /\ vlevel_wf (S d) (base d).
Proof.
  destruct (@formed (S d) d (VLParam d) ltac:(lia) (le_n _)) as [p [_ g]].
  pose proof (proj1 (proj2 (@formed (S d) d (peak d) ltac:(lia) p))) as a.
  unfold base,input. cbn [vlevel_wf]. repeat split;auto.
  exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf d)).
Qed.

Lemma wf_change w : vlevel_wf (S (length w)) (change w).
Proof.
  split;[exact (proj2 (wf _))|]. apply marked;[lia|].
  exact (proj1 (@formed (S (length w)) (length w) VLZero ltac:(lia) I)).
Qed.

Lemma price d xs : val xs (input d) = val xs (peak d) + weight (code d xs).
Proof. apply grows,le_n. Qed.

Lemma full d : weight (repeat true d) = d.
Proof. induction d;cbn;auto. Qed.

Lemma misses d xs : 0 < d -> ~leap (input d) (base d) d xs.
Proof.
  intros pos [lo hi]. unfold base in hi. cbn [vlevel_eval] in hi.
  rewrite strat_numeral_eval in hi. rewrite price in lo,hi.
  destruct (signal d xs (VLParam d)) as [opened closed].
  destruct (list_eq_dec Bool.bool_dec (code d xs) (repeat true d)) as [eq|ne].
  - specialize (opened eq). rewrite eq,full in lo. lia.
  - specialize (closed ne). lia.
Qed.

Lemma decode w xs : val xs (change w) <> val xs (base (length w)) ->
  code (length w) xs = w.
Proof.
  unfold change,base,input. cbn [vlevel_eval]. intro diff.
  apply (proj1 (proj2 (@locate w xs (peak (length w)) (le_n _)))). lia.
Qed.

Fixpoint slots (w:word) h :=
  match w with
  | [] => []
  | b::r => slots r h ++ [if b then h else 0]
  end.

Lemma width_slots w h : length (slots w h) = length w.
Proof. induction w;[reflexivity|cbn [slots length];rewrite length_app,IHw;cbn;lia]. Qed.

Lemma assignment w h : 0 < h -> forall tail,
  let xs := slots w h ++ tail in
  code (length w) xs = w /\ val xs (peak (length w)) <= h /\
  (w <> repeat false (length w) -> val xs (peak (length w)) = h).
Proof.
  intros pos. induction w as [|b w ih];intro tail;[cbn;intuition lia|].
  cbn [slots length peak code vlevel_eval repeat]. rewrite <-app_assoc.
  cbn [app]. specialize (ih ((if b then h else 0)::tail)). cbv zeta in ih.
  assert (atbit : nth (length w) (slots w h ++ (if b then h else 0)::tail) 0 =
      (if b then h else 0)).
  { rewrite <- (width_slots w h). apply nth_middle. }
  rewrite atbit. destruct ih as [a [le top]].
  destruct b.
  - destruct h;[lia|]. cbn [Nat.ltb Nat.leb]. rewrite a. repeat split;lia.
  - cbn [Nat.ltb Nat.leb]. rewrite a. split;[reflexivity|]. split;[lia|]. intro ne.
    specialize (top ltac:(intro e;apply ne;f_equal;exact e)). lia.
Qed.

Lemma repairs w : interior w ->
  exists xs, leap (input (length w)) (change w) (length w) xs.
Proof.
  intros [some miss]. destruct (sizes w) as [le [zero all]].
  assert (lt : weight w <> length w) by auto.
  set (h := length w - weight w). assert (pos : 0 < h) by (unfold h;lia).
  set (xs := slots w h ++ []). exists xs.
  destruct (assignment w pos []) as [a [_ hi]]. specialize (hi some). fold xs in a,hi.
  assert (cost : val xs (input (length w)) = length w).
  { rewrite price,a,hi. unfold h. lia. }
  split;[lia|]. unfold change. cbn [vlevel_eval].
  pose proof (proj2 (proj2 (@locate w xs (peak (length w)) (le_n _))) a).
  unfold input in cost. lia.
Qed.

Print Assumptions wf.
Print Assumptions wf_change.
Print Assumptions price.
Print Assumptions full.
Print Assumptions misses.
Print Assumptions decode.
Print Assumptions width_slots.
Print Assumptions assignment.
Print Assumptions repairs.
