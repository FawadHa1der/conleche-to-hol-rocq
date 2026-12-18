(** The pointed PER supplies a run on every well-formed type.
    A fixed evaluation at [] suffices to find the head. Determinism
    transports the resulting sort to all level valuations. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import SepFields NestNeutral PointHeads.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma point_env ls U G :
  VCtxWF venv_empty U G -> exists s, Env ls G s s /\ PointSub s.
Proof.
  induction G as [|A G ih]; intro wg.
  - exists (fun _ => point (VSort VLZero)). split; [exact I|].
    intros i. now exists (VSort VLZero).
  - destruct wg as [wg [u a]]. destruct (ih wg) as [s [env ps]].
    pose proof (valid_type (sound_strong (ls:=ls) (VIsDefEq_strong VEnvWF_empty wg a)) env)
      as dom.
    exists (vsubst_cons s (point (vsubst s A))). split.
    + exact (env_cons env dom (el_point dom)).
    + intros [|i]; [now exists (vsubst s A)|exact (ps i)].
Qed.

Theorem type_heads {U G e u} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G e (VSort u) ->
  exists t, VWHRedS venv_empty U vpat_empty G e t /\
    VWHNF venv_empty U vpat_empty G t /\
    (Neutral t \/ (exists v, t = VSort v) \/ exists A B, t = VForallE A B).
Proof.
  intros wg ty. destruct (point_env [] wg) as [s [env ps]].
  pose proof (el_code (valid_type (sound_strong (VIsDefEq_strong VEnvWF_empty wg ty)) env)) as c.
  remember (vsubst s e) as z eqn:ez in c.
  destruct c as [z u0 R w _|z u0 R w _ _ _|z X Y R w _ _|z X Y i j R F T w _ _ _ _ _];
    subst z; destruct (recover_head ps ty wg w) as [t [r [n o]]]; exists t;
    (split; [exact r|]; split; [exact n|]).
  - left. exact o.
  - right. left. now exists u0.
  - destruct o as [A [B [-> _]]]. right; right. now exists A, B.
  - destruct o as [A [B [-> _]]]. right; right. now exists A, B.
Qed.

Corollary type_whnf {U G e u} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G e (VSort u) ->
  exists t, VWHRedS venv_empty U vpat_empty G e t /\ VWHNF venv_empty U vpat_empty G t.
Proof.
  intros wg ty. destruct (type_heads wg ty) as [t [r [n _]]]. now exists t.
Qed.

Lemma sort_observation ls U G e u :
  VCtxWF venv_empty U G -> VIsDefEqU venv_empty U G e (VSort u) ->
  exists v, VWHRedS venv_empty U vpat_empty G e (VSort v) /\
            vlevel_eval ls v = vlevel_eval ls u.
Proof.
  intros wg h. destruct (point_env ls wg) as [s [env ps]].
  pose proof (sort_forcing wg (VIsDefEqU_symm h) env) as tag_eq.
  destruct (proj1 (tag_eq (vlevel_eval ls u))) as [v [wh hv]].
  - exists u. split; [constructor|reflexivity].
  - destruct h as [A eq].
    destruct (recover_head ps (VIsDefEq_refl_l eq) wg wh) as [t [r [n o]]].
    cbn [Origin] in o. subst t. now exists v.
Qed.

Theorem subject_sort {U G e u} :
  VCtxWF venv_empty U G -> VIsDefEqU venv_empty U G e (VSort u) ->
  exists v, VWHRedS venv_empty U vpat_empty G e (VSort v) /\ vlevel_equiv v u.
Proof.
  intros wg h. destruct (sort_observation [] wg h) as [v [r _]].
  exists v. split; [exact r|]. intro ls.
  destruct (sort_observation ls wg h) as [w [rw hw]].
  assert (same : VSort v = VSort w).
  { eapply VWHRedS_empty_determ; [exact r|apply VWHNF_sort|exact rw|apply VWHNF_sort]. }
  now injection same as ->.
Qed.

Print Assumptions point_env.
Print Assumptions type_heads.
Print Assumptions type_whnf.
Print Assumptions sort_observation.
Print Assumptions subject_sort.
