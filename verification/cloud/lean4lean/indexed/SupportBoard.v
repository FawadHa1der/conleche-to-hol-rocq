(** A greatest feasible bounded point on each binary support. *)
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
From Joint Require Import SupportCost.

Definition place s u b h i :=
  if nth i s 0 =? 0 then 0 else
  match charge s i u with
  | 0 => S (b + h)
  | S k => b - k
  end.
Definition board U s u b h := map (place s u b h) (seq 0 U).

Lemma coordinate U s u b h i : i < U ->
  nth i (board U s u b h) 0 = place s u b h i.
Proof.
  intro lt. unfold board. set (f := place s u b h).
  assert (a : i < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption. reflexivity.
Qed.

Lemma height U s u b h : Forall (fun x => x <= S (b+h)) (board U s u b h).
Proof.
  apply Forall_forall. intros x m. apply in_map_iff in m as [i [<- _]].
  unfold place. destruct (nth i s 0 =? 0), (charge s i u);lia.
Qed.

Lemma stays U s u b h : face U s s -> vlevel_wf U u -> val s u <= b ->
  face U s (board U s u b h).
Proof.
  intros p wf le i inside. rewrite coordinate by assumption. unfold place.
  destruct (Nat.eqb_spec (nth i s 0) 0);[lia|].
  pose proof (@ceiling_charge U s i u p inside ltac:(lia) wf).
  specialize (p i inside). destruct (charge s i u);lia.
Qed.

Lemma legal U s u b h : face U s s -> vlevel_wf U u -> val s u <= b ->
  val (board U s u b h) u <= b.
Proof.
  intros p wf le. destruct (le_lt_dec (val (board U s u b h) u) b);[assumption|].
  destruct (active (stays h p wf le) wf ltac:(lia)) as (i & inside & hit & pay & win).
  rewrite coordinate in win by assumption. unfold place in win.
  pose proof (@ceiling_charge U s i u p inside hit wf).
  destruct (Nat.eqb_spec (nth i s 0) 0), (charge s i u);lia.
Qed.

Theorem greatest U s u b h xs : face U s xs -> vlevel_wf U u -> val xs u <= b ->
  forall i, i < U -> Nat.min (nth i xs 0) (S (b+h)) <= nth i (board U s u b h) 0.
Proof.
  intros p wf le i inside. rewrite coordinate by assumption. unfold place.
  pose proof (@lower U s xs i u p wf). specialize (p i inside).
  destruct (Nat.eqb_spec (nth i s 0) 0),(charge s i u);lia.
Qed.

(** One point suffices to test a specified cut, independent of depth. *)
Theorem one U s u v b : face U s s -> vlevel_wf U u -> vlevel_wf U v ->
  ((exists xs, face U s xs /\ leap u v b xs) <->
    val s u <= b /\ b < val (board U s u b 0) v).
Proof.
  intros p wu wv. split.
  - intros [xs [f [lo hi]]]. split;[pose proof (minimum f wu);lia|].
    destruct (leap_clip (u:=u) (v:=v) (b:=b) (xs:=xs) (conj lo hi)) as [_ up].
    eapply Nat.lt_le_trans;[exact up|]. apply (@ZeroFace.mono U v _ _ wv).
    intros i lt. rewrite map_zero by reflexivity. unfold clip.
    now rewrite <- (Nat.add_0_r b) at 1;apply (@greatest U s u b 0 xs f wu lo).
  - intros [le hit]. exists (board U s u b 0). split;[apply stays;assumption|].
    split;[apply legal;assumption|exact hit].
Qed.

Print Assumptions coordinate.
Print Assumptions height.
Print Assumptions stays.
Print Assumptions legal.
Print Assumptions greatest.
Print Assumptions one.
