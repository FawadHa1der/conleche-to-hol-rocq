(** The depth cost of local computation is independent of the round
    policy and the global table. No assumption about transparency. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition local mode fuel env ps g e :=
  whnf_core_method (checker_mode mode fuel env ps) false g e.

Lemma expand_core mode fuel env ps g e :
  local mode (S fuel) env ps g e = whnf_core_step (checker_mode mode fuel env ps) fuel env ps false g e.
Proof. reflexivity. Qed.

Lemma apply_batch mode env ps g n bi A b x xs fuel :
  local mode (S fuel) env ps g (core_apps (ELam n bi A b) (x::xs)) =
  local mode fuel env ps g (core_beta (ELam n bi A b) (x::xs)).
Proof.
  destruct (ExecutableIota.app_shape (ELam n bi A b) x xs) as (f & z & h).
  change (core_apps (ELam n bi A b) (x::xs) = EApp f z) in h.
  rewrite expand_core,h. unfold whnf_core_step. rewrite <-h,ExecutableIota.spine_apps,app_nil_r.
  destruct fuel; reflexivity.
Qed.

Lemma core_var mode env ps g i A fuel :
  nth_error (bound_context g) i = Some (Build_binding A None) ->
  local mode (S fuel) env ps g (EBVar i) = Accept (EBVar i).
Proof. intro h. rewrite expand_core. unfold whnf_core_step. now rewrite h. Qed.

Lemma core_neutral mode env ps g i A x xs fuel :
  nth_error (bound_context g) i = Some (Build_binding A None) ->
  local mode (S fuel) env ps g (core_apps (EBVar i) (x::xs)) =
  match fuel with
  | 0 => Decline OutOfFuel
  | S _ => Accept (core_apps (EBVar i) (x::xs))
  end.
Proof.
  intro slot. destruct (ExecutableIota.app_shape (EBVar i) x xs) as (f & z & h).
  change (core_apps (EBVar i) (x::xs) = EApp f z) in h.
  rewrite expand_core,h. unfold whnf_core_step. rewrite <-h,ExecutableIota.spine_apps,app_nil_r.
  destruct fuel as [|n]; [reflexivity|]. cbn [core_spine].
  pose proof (core_var mode env ps n slot) as v. unfold local in v. rewrite v.
  cbn [bind]. unfold core_reduce_quotient,core_reduce_recursor.
  rewrite ExecutableIota.spine_apps,app_nil_r. reflexivity.
Qed.

Theorem stable mode env ps env' ps' g f : forall e,program g e ->
  local mode f env ps g e=core f env' ps' g e.
Proof.
  induction f as [|f ih];intros e pg;[reflexivity|].
  destruct pg as [k [p [t [sg [sc ->]]]]].
  assert (pg:program g (emit p t)) by (exists k,p,t;auto).
  destruct (@shape p t k sc []) as [(i & xs & lt & h)|(n & bi & A & b & xs & h)].
  - destruct (sg i lt) as [a slot]. pose proof (Reopen.spine_rebuild h) as r.
    change (core_apps (EBVar i) xs=emit p t) in r. rewrite <-r.
    destruct xs as [|x xs].
    + change (local mode (S f) env ps g (EBVar i)=core (S f) env' ps' g (EBVar i)).
      now rewrite (core_var mode env ps f slot),(ArrowMachine.core_var env' ps' f slot).
    + now rewrite (core_neutral mode env ps x xs f slot),(ArrowMachine.core_neutral env' ps' x xs f slot).
  - pose proof (Reopen.spine_rebuild h) as r.
    change (core_apps (ELam n bi A b) xs=emit p t) in r. rewrite <-r in pg |- *.
    destruct xs as [|x xs];[reflexivity|]. rewrite apply_batch,ArrowMachine.apply_batch.
    destruct (batch n bi A b x xs) as [z [one many]]. apply ih.
    exact (progress_scope pg (VRTC_head one many)).
Qed.

Print Assumptions apply_batch.
Print Assumptions core_var.
Print Assumptions core_neutral.
Print Assumptions stable.
