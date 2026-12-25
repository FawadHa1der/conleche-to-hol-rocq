(** A suspended body below h metadata layers. The hook runs before
    beta, so the h extra depth units are charged only after that test. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Joint Require PolicyCore.
From Front Require Import HeadScan HeadStep.
From Bridge Require Bare.
From Live Require Metadata Suspend Resume.
From Peel Require Strip.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma subst h y t :
  instantiate_many (Metadata.layers h y) [t]=Metadata.layers h (instantiate_many y [t]).
Proof. induction h;[reflexivity|exact (f_equal EMData IHh)]. Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Lemma inside f j b a h y t :
  whnf_core_step (checker_mode mode f env ps) f env ps false g
    (EApp (ELam j b a (Metadata.layers h y)) t)=
  PolicyCore.local mode (f-h) env ps g (instantiate_many y [t]).
Proof.
  change (PolicyCore.local mode (S f) env ps g
    (core_apps (ELam j b a (Metadata.layers h y)) [t])=PolicyCore.local mode (f-h) env ps g (instantiate_many y [t])).
  rewrite PolicyCore.apply_batch.
  assert (eq:core_beta (ELam j b a (Metadata.layers h y)) [t]=
      instantiate_many (Metadata.layers h y) [t]) by (destruct (Metadata.layers h y);reflexivity).
  rewrite eq,subst. apply Metadata.depth.
Qed.

Lemma beta m f j b a h y t : Suspend.frozen y=true ->
  run (S m) f (EApp (ELam j b a (Metadata.layers h y)) t)=
    if S h<=?f then Accept (instantiate_many y [t]) else Decline OutOfFuel.
Proof.
  cbn [run_whnf_rounds]. unfold step,whnf_round_step. rewrite inside.
  destruct (Nat.leb_spec (S h) f).
  - destruct (f-h) as [|k] eqn:diff;[lia|].
    destruct y;try discriminate;try reflexivity;[destruct l|destruct l];try discriminate;reflexivity.
  - now replace (f-h) with 0 by lia.
Qed.

Theorem raw p m f n y t h : Strip.binds env n h y -> Suspend.frozen y=true ->
  run m f (start p (call n t))=
   if Bare.hook n t then Resume.alarm_response p m f 0 else
   if (1<?m) && enter p f && (S h<=?f)
   then Accept (instantiate_many y [t]) else Decline OutOfFuel.
Proof.
  intros (i & ty & hint & j & b & a & hit) fr.
  destruct m as [|m];[now destruct (Bare.hook n t)|].
  cbn [run_whnf_rounds]. rewrite (@Bare.initial mode env ps g n i ty hint _ hit f p t).
  destruct (Bare.hook n t).
  - unfold Resume.alarm_response. cbn [Bare.gate]. now destruct (enter p f).
  - destruct m as [|m],(enter p f);try reflexivity. apply beta. exact fr.
Qed.

Theorem last p m f n y t h :
  Strip.binds env n h y -> Suspend.frozen y=true -> safe t ->
  run m f (start p (call n t))=
   if (1<?m) && enter p f && (S h<=?f)
   then Accept (instantiate_many y [t]) else Decline OutOfFuel.
Proof.
  intros get fr guard. rewrite (@raw p m f n y t h get fr).
  specialize (guard n). rewrite Bare.native_test in guard.
  destruct (Bare.hook n t);congruence.
Qed.
End Run.

Print Assumptions subst.
Print Assumptions inside.
Print Assumptions beta.
Print Assumptions raw.
Print Assumptions last.
