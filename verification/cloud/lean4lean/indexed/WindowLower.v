(** The unbounded escape and the independent edits share the signal
    coordinate. The excluded supports cost at most U times (2^(S k) + 2^(S h)). *)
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
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

Lemma prices d w i : vlevel_wf d (reference d) /\ vlevel_wf d (edit d w i).
Proof.
  pose proof (proj1 (@formed d d VLZero (le_n _) I)) as p.
  pose proof (proj1 (proj2 (@formed d d _ (le_n _) p))) as a.
  pose proof (proj1 (proj2 (@formed d d _ (le_n _) (@WinnerPeak.scoped d i d (le_n _))))) as b.
  unfold reference,edit. split;[exact (conj a p)|]. split;[split;[|exact b]|exact p].
  unfold omit.
  assert (sub : incl (remove (list_eq_dec Bool.bool_dec) w (words d)) (words d))
    by (intros x m;apply in_remove in m;tauto).
  revert sub. generalize (remove (list_eq_dec Bool.bool_dec) w (words d)).
  induction l as [|r rs ih];intro sub;[exact a|].
  split;[|apply ih;intros x m;apply sub;now right].
  apply marked;[|exact p]. apply Nat.eq_le_incl. apply lengths,sub. now left.
Qed.

Lemma formed_all h k w i :
  vlevel_wf (width h k) (base h k) /\ vlevel_wf (width h k) (change h k w i) /\ vlevel_wf (width h k) (out h k).
Proof.
  assert (num : forall j0, vlevel_wf (width h k) (strat_numeral j0))
    by (intro j0;exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf j0))).
  assert (wrap_ok : forall u, vlevel_wf (width h k) u -> vlevel_wf (width h k) (wrap h k u)).
  { intros u wf. split;[split;[exact wf|apply outside_wf;unfold width;lia]|].
    exact (proj2 (proj2 (@formed (width h k) h _ ltac:(unfold width;lia) (num _)))). }
  destruct (prices (width h k) w i) as [a b]. split;[now apply wrap_ok|].
  split;[now apply wrap_ok|]. split;[apply num|]. split;[now apply wrap_ok|].
  exact (proj2 (proj2 (@formed (width h k) h (VLParam (h+k)) ltac:(unfold width;lia) (le_n _)))).
Qed.

Lemma repair h k w i : length w = width h k -> window h k w -> In i (positions w) ->
  exists xs, leap (change h k w i) (out h k) (S (width h k)) xs.
Proof.
  intros len [absent active] hit.
  assert (ne : w <> repeat true (length w)).
  { rewrite len. intro e. apply absent. rewrite e.
    replace (width h k) with (S k+h) by (unfold width;lia).
    rewrite repeat_app,skipn_app,repeat_length,Nat.sub_diag,skipn_all2 by (rewrite repeat_length;lia).
    reflexivity. }
  destruct (repairs ne hit) as [xs [le gt]]. rewrite len in le,gt. exists xs.
  assert (top : S (width h k) < val xs (reference (width h k))).
  { apply Nat.nle_gt. intro lo. apply (@barrier (width h k) xs ltac:(unfold width;lia)). now split. }
  assert (diff : val xs (edit (width h k) w i) <> val xs (reference (width h k))) by lia.
  apply changed_iff in diff as [mask _].
  destruct (WindowGuard.masks h k xs) as [a b]. fold (width h k) in a,b. rewrite mask in a,b.
  rewrite a in absent. assert (live : val xs (outside h k) <> 0) by tauto.
  pose proof (proj2 (signal h xs (strat_numeral (S (S (width h k))))) absent) as small.
  pose proof (@peak_le h (width h k) xs ltac:(unfold width;lia)).
  pose proof (@outside_le h k (width h k) xs ltac:(unfold width;lia)).
  assert (pay : val xs (peak (width h k)) <= val xs (edit (width h k) w i)).
  { unfold edit. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val xs (peak (width h k)));lia. }
  unfold leap,change,out,base,wrap,floor. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val xs (outside h k));split;lia.
Qed.

Lemma critical h k u : 0 < h -> vlevel_wf (width h k) u ->
  (forall xs, val xs u <= val xs (base h k)) ->
  let E := env (h+k) u (out h k) in
  (collapsed E <-> exists xs, leap u (out h k) (S (width h k)) xs) /\
  (at_number E (S (S (width h k))) <-> exists xs, leap u (out h k) (S (width h k)) xs).
Proof.
  intros pos wu le. cbv zeta. unfold env.
  pose proof (@valid_one (h+k) u (out h k) wu (proj2 (proj2 (formed_all h k [] 0)))) as ok.
  assert (escape : exists n v xs, In (n,v) [(nameF,out h k)] /\ gap u v xs).
  { destruct (WindowWorld.rises h k (S (S (S (width h k)) + depth (out h k)))) as [xs [lo hi]].
    exists nameF,(out h k),xs. split;[now left|]. unfold gap. specialize (le xs). lia. }
  assert (all : (exists xs, leap u (out h k) (S (width h k)) xs) ->
      forall b, crosses (fun _ => u) [(nameF,out h k)] b).
  { intros [xs cut] b. destruct (Nat.lt_trichotomy b (S (width h k))) as [lt|[->|gt]].
    - exists nameF,(out h k),[]. split;[now left|]. split.
      + pose proof (@WindowWorld.low h k pos). specialize (le []). lia.
      + unfold out. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia.
    - exists nameF,(out h k),xs. now split;[left|].
    - destruct (WindowWorld.rises h k (S b)) as [ys [lo hi]].
      exists nameF,(out h k),ys. split;[now left|]. specialize (le ys). split;lia. }
  assert (one : crosses (fun _ => u) [(nameF,out h k)] (S (width h k)) ->
      exists xs, leap u (out h k) (S (width h k)) xs).
  { intros (n & v & xs & [eq|[]] & cut). injection eq as <- <-. eauto. }
  rewrite (rank_exact ok),(collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok),(escape_spec ok). split;split.
  - intros [a _]. apply one,a.
  - intro a. split;[apply all,a|exact escape].
  - intro a. apply one,a. lia.
  - intros a b _. apply all,a.
Qed.

Theorem hidden h k n (t:machine n) (P:VEnv -> Prop) :
  0 < h -> (P = collapsed \/ P = fun E => at_number E (S (S (width h k)))) ->
  (forall u, vlevel_wf (width h k) u -> (run t u = true <-> P (env (h+k) u (out h k)))) ->
  width h k * 2^(width h k - 1) <= n + width h k * (2^(S k) + 2^(S h)).
Proof.
  intros pos choice ok. rewrite <-(HiddenCount.size t (base h k)).
  apply (@many h k _ (fun w i xs => val xs (change h k w i) <> val xs (base h k))).
  - intros w i len win hit. apply separate.
    destruct (formed_all h k w i) as [a [b _]].
    pose proof (@critical h k _ pos a (fun xs => le_n _)) as l.
    pose proof (@critical h k _ pos b (gap0 h k w i)) as r.
    pose proof (ok _ a) as x. pose proof (ok _ b) as y.
    pose proof (@repair h k w i len win hit) as yes.
    assert (no : ~exists xs, leap (base h k) (out h k) (S (width h k)) xs)
      by (intros [xs test];exact (@misses h k xs test)).
    intro eq. rewrite eq in y. destruct choice as [->| ->];cbv beta zeta in x,y,l,r;tauto.
  - intros w i r j xs a b.
    assert (must : forall w i, val xs (change h k w i) <> val xs (base h k) ->
      code (width h k) xs = w /\ val xs (other (width h k) i) < val xs (peak (width h k))).
    { intros p j0 ne. apply changed_iff. intro eq. apply ne.
      unfold change,base,wrap. cbn [vlevel_eval]. now rewrite eq. }
    apply must in a as [<- e],b as [<- f]. split;[reflexivity|].
    exact (@WinnerLower.unique _ _ _ _ e f).
Qed.

Theorem both h k n (t:strategy n) : 0 < h -> WinnerGame.solves (h+k) t ->
  width h k * 2^(width h k - 1) <= n + width h k * (2^(S k) + 2^(S h)).
Proof.
  intros pos good. apply (@hidden h k n (WinnerGame.freeze t (out h k)) collapsed pos);[now left|].
  intros u wu. rewrite WinnerGame.frozen. apply good;[exact wu|].
  exact (proj2 (proj2 (formed_all h k [] 0))).
Qed.

Print Assumptions prices.
Print Assumptions formed_all.
Print Assumptions repair.
Print Assumptions critical.
Print Assumptions hidden.
Print Assumptions both.
