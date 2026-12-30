(** What would it take to transfer the certificate back to the original
    singleton theory? This is exactly conservativity of definitional
    equality between independently typed closed terms. The extension
    can have new inhabitants, and the proof of equality can use them. *)
From Cancel Require Export Resolution.
From LeanPort Require Import PatternConfluence InjectivityPreservation.
From Reach Require Retract Gap Probe.
From Joint Require Import MotiveDeclHistory.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition conservative (A E : VEnv) :=
  forall U x y T,
    VHasType A U [] x T -> VHasType A U [] y T ->
    VIsDefEq E U [] x y T -> VIsDefEq A U [] x y T.

Section Extension.
Context {A E : VEnv} {c : name} {ci : VConstant}
        (wf : VEnvWF A) (ty : VConstantWF A ci) (add : venv_add_const A c ci = Some E).

Lemma old_term U x T : VHasType A U [] x T -> vexpr_no_const c x.
Proof.
  intro tx. pose proof (ac_none add) as absent.
  destruct (VEnvWF_no_const wf absent) as [cs ds].
  exact (proj1 (VIsDefEq_no_const absent cs ds (Forall_nil _) tx)).
Qed.

Theorem fresh_conservative : DefEqInjectivity A -> conservative A E.
Proof.
  intros inj U x y T tx ty' eq.
  destruct (@abstract_eq A E c ci wf ty add U [] x y T I eq)
    as (d&vs&_&_&_&_&_&_&wh&h).
  rewrite (erase_c_no_const _ _ (old_term tx)),
    (erase_c_no_const _ _ (old_term ty')) in h.
  set (H := ac_cbot ci vs).
  assert (w : VCtxLiftN (length H) 0 [] H).
  { replace H with (H ++ []) at 2 by apply app_nil_r. exact (VCtxLiftN_zero _ _ eq_refl). }
  destruct (VIsDefEq_closedN (VEnvWF_closed wf) tx I) as [cx _].
  destruct (VIsDefEq_closedN (VEnvWF_closed wf) ty' I) as [cy _].
  assert (small : VIsDefEqU A U [] x y).
  { apply (proj1 (defeq_weakN_iff inj wh w)).
    rewrite (@vclosedN_vliftN_eq x _ _ cx), (@vclosedN_vliftN_eq y _ _ cy).
    eexists. exact h. }
  destruct small as [S e].
  destruct (@VIsDefEq_uniq_same A U [] x y y S T wf inj I e ty') as [u cast].
  exact (VDF_defeqDF cast e).
Qed.
End Extension.

Print Assumptions old_term.
Print Assumptions fresh_conservative.

(** If a theory extending the singleton supplies a closed inhabitant of
    each bottom type, conservativity in that extension cancels the
    otherwise unreachable binder in Typed.typed_bottom. *)
Theorem filled_reflects E : VEnvWF E -> venv_ordered model E ->
  filled E -> conservative model E -> DefEqInjectivity model.
Proof.
  intros wf ord fill back. apply down_at_suffices, typed_suffices.
  intros U u T x y wu tx ty eq.
  pose proof (@align_eq U [bottom_at u] x y T
    (conj I (bottom_type model U u [] wu)) (typed_under u tx) eq) as h.
  destruct (fill U u wu) as [a ta].
  pose proof (VIsDefEq_instN (VEnvWF_closed wf) ta
    (VEnvOrdered_preserve_VIsDefEq ord h) (VCtxInstN_zero [] a (bottom_at u))) as low.
  destruct (closed_typed tx) as [cx ct].
  rewrite (@vclosedN_vinst_eq x _ _ cx), (@vclosedN_vinst_eq y _ _ (proj1 (closed_typed ty))),
    (@vclosedN_vinst_eq T _ _ ct) in low.
  exact (back _ _ _ _ tx ty low).
Qed.

Theorem conservative_iff : DefEqInjectivity model <-> conservative model Omega.E.
Proof.
  split.
  - exact (fresh_conservative Retract.wf Omega.validity Omega.add).
  - apply (filled_reflects Omega.wf (ac_ord Omega.add)).
    intros U u wu. exists (VConst Omega.key [u]).
    exact (omega_at (venv_add_const_lookup_self _ _ _ Omega.add) wu).
Qed.

Theorem original_certificate : certifiable Probe.base <-> conservative model Omega.E.
Proof. rewrite Gap.exact_premise. exact conservative_iff. Qed.

Print Assumptions filled_reflects.
Print Assumptions conservative_iff.
Print Assumptions original_certificate.
