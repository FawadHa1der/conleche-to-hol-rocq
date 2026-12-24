(** Two queries recover every cut and the escape bit on a support.
    The first answer bounds every active cost, even at unknown depth. *)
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
From Joint Require Import SupportCost SupportBoard.

Definition surplus U s u v t :=
  exists i, i < U /\ 0 < nth i s 0 /\ 0 < charge s i v /\
    (charge s i u = 0 \/ charge s i u + t < charge s i v).

Lemma detect U s u v b t xs :
  face U s xs -> vlevel_wf U u -> vlevel_wf U v ->
  val s v <= b+t -> val xs u <= b -> b+t < val xs v -> surplus U s u v t.
Proof.
  intros p wu wv a c d. destruct (active p wv ltac:(lia)) as (i & inside & hit & price & win).
  pose proof (@lower U s xs i u p wu). exists i. repeat split;lia.
Qed.

Lemma realize U s u v b t h :
  face U s s -> vlevel_wf U u -> vlevel_wf U v ->
  val s u <= b -> t <= h -> surplus U s u v t ->
  b+t < val (board U s u b h) v.
Proof.
  intros p wu wv a le (i & inside & hit & price & win).
  pose proof (@lower U s (board U s u b h) i v (stays h p wu a) wv price) as paid.
  rewrite coordinate in paid by assumption. unfold place in paid.
  destruct (Nat.eqb_spec (nth i s 0) 0), (charge s i u);lia.
Qed.

Lemma observe U s u v b t h :
  face U s s -> vlevel_wf U u -> vlevel_wf U v ->
  val s u <= b -> val s v <= b+t -> t <= h ->
  (b+t < val (board U s u b h) v <-> surplus U s u v t).
Proof.
  intros p wu wv a c le. split;[|apply realize;assumption].
  exact (@detect U s u v b t _ (stays h p wu a) wu wv c (legal h p wu a)).
Qed.

Lemma cuts U s u v b :
  face U s s -> vlevel_wf U u -> vlevel_wf U v ->
  ((exists xs, face U s xs /\ leap u v b xs) <->
   val s u <= b /\ (b < val s v \/ surplus U s u v 0)).
Proof.
  intros p wu wv. split.
  - intros [xs [f [lo hi]]]. split;[pose proof (minimum f wu);lia|].
    destruct (lt_dec b (val s v));[now left|right].
    exact (@detect U s u v b 0 _ f wu wv ltac:(lia) lo ltac:(lia)).
  - intros [le [hit|rise]];[now exists s|]. exists (board U s u b 0).
    pose proof (@realize U s u v b 0 0 p wu wv le (le_n _) rise).
    split;[now apply stays|]. split;[now apply legal|lia].
Qed.

Lemma pulse_face U s xs b t :
  face U s xs -> face U s (map (pulse b t) xs).
Proof.
  intros p i lt. rewrite map_zero by (unfold pulse;reflexivity).
  specialize (p i lt). unfold pulse. destruct (Nat.leb_spec (nth i xs 0) b);lia.
Qed.

Lemma uncharged U s u v t :
  face U s s -> vlevel_wf U v -> surplus U s u v (val s v) ->
  surplus U s u v t.
Proof.
  intros p wv (i & inside & hit & price & win).
  pose proof (@ceiling_charge U s i v p inside hit wv).
  exists i. repeat split;lia.
Qed.

Theorem escape U s u v :
  face U s s -> vlevel_wf U u -> vlevel_wf U v ->
  ((exists xs, face U s xs /\ gap u v xs) <-> surplus U s u v (val s v)).
Proof.
  intros p wu wv. split.
  - intros [xs [f g]]. set (m := S (depth u) + val s v).
    destruct (pulsed (val xs u) m xs u) as [_ [le _]].
    destruct (pulsed (val xs u) m xs v) as [_ [_ gt]].
    exact (@detect U s u v (S (depth u)) (val s v) _
      (pulse_face (val xs u) m f) wu wv ltac:(lia) (le (le_n _)) (gt g)).
  - intro huge. pose proof (@uncharged U s u v (depth v) p wv huge) as rise.
    exists (board U s u (val s u) (depth v)).
    split;[apply stays;auto|]. unfold gap.
    pose proof (legal (depth v) p wu (le_n _)).
    pose proof (@realize U s u v (val s u) (depth v) (depth v) p wu wv
      (le_n _) (le_n _) rise). lia.
Qed.

Print Assumptions detect.
Print Assumptions realize.
Print Assumptions observe.
Print Assumptions cuts.
Print Assumptions pulse_face.
Print Assumptions uncharged.
Print Assumptions escape.
