(** Keep the signal in the pool of ordinary coordinates. Reserve
    two small sets of supports to supply the unbounded witness. *)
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

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.

Fixpoint outside h k :=
  match k with
  | 0 => VLZero
  | S j => VLMax (outside h j) (VLParam (h+j))
  end.

Lemma outside_wf h k U : h+k <= U -> vlevel_wf U (outside h k).
Proof. induction k;intro le;[exact I|split;[apply IHk|];cbn;lia]. Qed.

Lemma outside_le h k d xs : h+k <= d -> val xs (outside h k) <= val xs (peak d).
Proof.
  intro le. induction k as [|k ih];[cbn;lia|].
  cbn [outside vlevel_eval]. specialize (ih ltac:(lia)).
  pose proof (@included d d (h+k) xs ltac:(lia) ltac:(lia)).
  pose proof (proj1 (bounds d d xs)). lia.
Qed.

Lemma split_mask h k xs :
  exists r, length r = k /\ code (h+k) xs = r ++ code h xs /\
    (r = repeat false k <-> val xs (outside h k) = 0).
Proof.
  induction k as [|k [r [len [mask off]]]].
  - exists []. rewrite Nat.add_0_r. cbn. tauto.
  - exists ((0 <? nth (h+k) xs 0)::r). rewrite Nat.add_succ_r.
    cbn [length code outside vlevel_eval repeat app]. rewrite mask,len.
    split;[reflexivity|]. split;[reflexivity|].
    destruct (nth (h+k) xs 0);cbn [Nat.ltb Nat.leb];split.
    + intro hit. injection hit as e. apply off in e. lia.
    + intro hit. f_equal. apply off. lia.
    + discriminate.
    + lia.
Qed.

Lemma masks h k xs :
  let w := code (S (h+k)) xs in
  skipn (S k) w = code h xs /\
  (firstn k (List.tl w) = repeat false k <-> val xs (outside h k) = 0).
Proof.
  destruct (split_mask h k xs) as [r [len [eq off]]].
  cbn [code skipn List.tl]. rewrite eq,skipn_app,firstn_app,len,Nat.sub_diag.
  rewrite skipn_all2 by lia. rewrite firstn_all2 by lia.
  cbn. now rewrite app_nil_r.
Qed.

Lemma closed h xs a b : code h xs <> repeat true h ->
  val xs (gate h a) = val xs (gate h b).
Proof.
  induction h as [|h ih];[now intros []|].
  cbn [code repeat gate vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth h xs 0);[reflexivity|]. intro ne.
  rewrite ih;[reflexivity|]. intro same. apply ne. now rewrite same.
Qed.

Lemma cap h xs z :
  val xs (gate h z) <= Nat.max (val xs z) (val xs (peak h)).
Proof.
  induction h;[cbn;lia|]. cbn [gate vlevel_eval peak].
  unfold vlevel_imax_nat. destruct (nth h xs 0);lia.
Qed.

Lemma peak_le h d xs : h <= d -> val xs (peak h) <= val xs (peak d).
Proof.
  intro le. induction le;[lia|]. cbn [peak vlevel_eval]. lia.
Qed.

Lemma off d xs : val xs (peak d) = 0 -> code d xs = repeat false d.
Proof.
  induction d as [|d ih];[reflexivity|]. cbn [peak code vlevel_eval repeat].
  intro zero. rewrite ih by lia. destruct (nth d xs 0);[reflexivity|lia].
Qed.

Print Assumptions outside_wf.
Print Assumptions outside_le.
Print Assumptions split_mask.
Print Assumptions masks.
Print Assumptions closed.
Print Assumptions cap.
Print Assumptions peak_le.
Print Assumptions off.
