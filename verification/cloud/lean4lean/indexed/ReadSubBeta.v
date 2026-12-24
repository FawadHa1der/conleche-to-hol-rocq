(** The reader maps each executable head-beta contraction to exactly one
    semantic weak-head step, even for open bodies and nonempty universe
    vectors. With no pattern rules this also reflects every semantic step.
    This compares reductions only. It assumes no typing judgment. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  PatternConfluence.
From Joint Require Import ArrowReader CallReader ReadSub.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Paths.
Context (ps : list name) (d : nat) (env : VEnv) (U : nat) (G : list VExpr).

Lemma raw_read pat e y : raw e y ->
  forall E, read ps d e = Some E ->
  exists Y, read ps d y = Some Y /\ VWHRed env U pat G E Y.
Proof.
  induction 1 as [n bi a b x|f g x _ ih]; intros E h; cbn [read] in h.
  - destruct (read ps d a) as [A|] eqn:dom, (read ps (S d) b) as [B|] eqn:body,
      (read ps d x) as [X|] eqn:arg; try discriminate.
    injection h as <-. exists (vinst0 B X). split.
    + exact (@read_instantiate ps d b B x X body arg).
    + apply VWHR_beta.
  - destruct (read ps d f) as [F|] eqn:fn, (read ps d x) as [X|] eqn:arg; try discriminate.
    injection h as <-. destruct (ih _ eq_refl) as [F' [out step]].
    exists (VApp F' X). split; [cbn [read]; now rewrite out, arg|now apply VWHR_app].
Qed.

Lemma raw_reads pat e y : VRTClosure raw e y ->
  forall E, read ps d e = Some E ->
  exists Y, read ps d y = Some Y /\ VWHRedS env U pat G E Y.
Proof.
  induction 1 as [|x y _ ih step]; intros E h.
  - exists E. split; [assumption|constructor].
  - destruct (ih _ h) as [X [r steps]].
    destruct (raw_read pat step r) as [Y [q s]].
    exists Y. exact (conj q (VRTC_tail steps s)).
Qed.

Theorem read_beta_batch pat n bi a b x xs E :
  read ps d (core_apps (ELam n bi a b) (x::xs)) = Some E ->
  exists Y Z, read ps d (core_beta (ELam n bi a b) (x::xs)) = Some Y /\
    VWHRed env U pat G E Z /\ VWHRedS env U pat G Z Y.
Proof.
  intro h. destruct (batch n bi a b x xs) as [z [first rest]].
  destruct (raw_read pat first h) as [Z [q step]].
  destruct (raw_reads pat rest q) as [Y [out steps]].
  exists Y, Z. exact (conj out (conj step steps)).
Qed.

Lemma read_app_shape e F X : read ps d e = Some (VApp F X) ->
  exists f x, e = EApp f x /\ read ps d f = Some F /\ read ps d x = Some X.
Proof.
  destruct e; cbn [read]; intro h; try discriminate;
    repeat match type of h with
    | context [if ?p then _ else _] => destruct p
    | context [vlevel_of_level ps ?u] => destruct (vlevel_of_level ps u)
    | context [arguments ps ?us] => destruct (arguments ps us)
    | context [match read ps ?k ?t with _ => _ end] => destruct (read ps k t) eqn:?
    end; try discriminate.
  injection h; intros; subst. eauto.
Qed.

Lemma read_lam_shape e A B : read ps d e = Some (VLam A B) ->
  exists n bi a b, e = ELam n bi a b /\ read ps d a = Some A /\ read ps (S d) b = Some B.
Proof.
  destruct e; cbn [read]; intro h; try discriminate;
    repeat match type of h with
    | context [if ?p then _ else _] => destruct p
    | context [vlevel_of_level ps ?u] => destruct (vlevel_of_level ps u)
    | context [arguments ps ?us] => destruct (arguments ps us)
    | context [match read ps ?k ?t with _ => _ end] => destruct (read ps k t) eqn:?
    end; try discriminate.
  injection h; intros; subst. do 4 eexists. eauto.
Qed.

Lemma raw_reflect_read E Y : VWHRed env U vpat_empty G E Y ->
  forall e, read ps d e = Some E ->
  exists y, raw e y /\ read ps d y = Some Y.
Proof.
  induction 1 as [F F' X _ ih|F X X' major _ _|A B X|p r t m1 m2 extra _ _]; intros e h.
  - destruct (read_app_shape h) as (f & x & -> & fn & arg).
    destruct (ih _ fn) as [g [step q]].
    exists (EApp g x). split; [now apply raw_app|cbn [read]; now rewrite q, arg].
  - exfalso. exact (VIsMajorPremise_vpat_empty major).
  - destruct (read_app_shape h) as (f & x & -> & fn & arg).
    destruct (read_lam_shape fn) as (n & bi & a & b & -> & dom & body).
    exists (instantiate b x). split; [constructor|].
    exact (@read_instantiate ps d b B x X body arg).
  - exact (False_rect _ extra).
Qed.

Theorem read_path_iff e E Y : read ps d e = Some E ->
  (VWHRedS env U vpat_empty G E Y <->
   exists y, VRTClosure raw e y /\ read ps d y = Some Y).
Proof.
  intro h. split.
  - induction 1 as [|X Y _ [x [steps q]] step].
    + exists e. exact (conj VRTC_rfl h).
    + destruct (raw_reflect_read step q) as [y [r out]].
      exists y. exact (conj (VRTC_tail steps r) out).
  - intros [y [steps out]].
    destruct (raw_reads vpat_empty steps h) as [Z [q s]].
    now rewrite out in q; injection q as <-.
Qed.

Theorem read_normal_iff e E : read ps d e = Some E ->
  (VWHNF env U vpat_empty G E <-> forall y, ~ raw e y).
Proof.
  intro h. split; intros nf y step.
  - destruct (raw_read vpat_empty step h) as [Y [_ s]]. exact (nf _ s).
  - destruct (raw_reflect_read step h) as [z [s _]]. exact (nf _ s).
Qed.
End Paths.

Print Assumptions raw_read.
Print Assumptions raw_reads.
Print Assumptions read_beta_batch.
Print Assumptions read_app_shape.
Print Assumptions read_lam_shape.
Print Assumptions raw_reflect_read.
Print Assumptions read_path_iff.
Print Assumptions read_normal_iff.
