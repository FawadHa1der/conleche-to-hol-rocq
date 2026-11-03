(** Closed rule readings and telescope fits survive fresh declarations.
    A recursor invariant can keep its established semantic witnesses when
    later declarations add new constants, including new argument terms. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel.
Import ListNotations.
Set Implicit Arguments.
Module RecursorTransfer.
Section Transfer.
Context {V : Type} `{ST : SetTheory V}.
Variable (cval : Name -> (Name -> nat) -> V) (env : Env) (ci : ConstantInfo)
  (value : (Name -> nat) -> V).
Hypothesis fresh : Env_find env (ci_name ci) = None.
Let env' := mkEnv (ci :: env_consts env) (env_tables env).
Let cval' := extend_cval cval (ci_name ci) value.
Definition ClosedReading phi e v := forall rho,
  WellDenoted cval env phi rho e /\ interp cval env phi rho e = v.
Theorem closed_reading_extend : forall phi e v,
  ClosedReading phi e v -> forall rho,
  WellDenoted cval' env' phi rho e /\ interp cval' env' phi rho e = v.
Proof.
  intros phi e v hr rho; destruct (hr rho) as [hw hv].
  destruct (interp_WellDenoted_extend cval env ci value phi e rho fresh hw) as [he hw']; auto.
  split; [exact hw'|etransitivity; [exact he|exact hv]].
Qed.
Theorem teleFit_extend_iff : forall xs phi rho T rest,
  WellDenoted cval env phi rho T ->
  (SpineModel.TeleFit cval env phi rho T xs rest <->
   SpineModel.TeleFit cval' env' phi rho T xs rest).
Proof.
  induction xs as [|a xs ih]; intros phi rho T rest hw.
  - destruct (interp_WellDenoted_extend cval env ci value phi T rho fresh hw) as [he hw'].
    fold cval' env' in he.
    split; intro hfit; apply SpineModel.fit_nil_inv in hfit; subst rest.
    + rewrite <- he; constructor.
    + rewrite he; constructor.
  - split; intro hfit; inversion hfit; subst; clear hfit;
      cbn [WellDenoted] in hw; destruct hw as [hwA [hA [hwB hB]]].
    + destruct (interp_WellDenoted_extend cval env ci value phi A rho fresh hwA) as [he hwA'].
      fold cval' env' in he.
      apply SpineModel.fit_cons.
      * rewrite he; assumption.
      * apply (proj1 (ih phi (push a rho) B rest (hwB a H3))); assumption.
    + destruct (interp_WellDenoted_extend cval env ci value phi A rho fresh hwA) as [he hwA'].
      fold cval' env' in he.
      assert (ha : a ∈ˢ interp cval env phi rho A) by (rewrite <- he; assumption).
      apply SpineModel.fit_cons; [exact ha|].
      apply (proj2 (ih phi (push a rho) B rest (hwB a ha))); assumption.
Qed.
End Transfer.
End RecursorTransfer.
Print Assumptions RecursorTransfer.teleFit_extend_iff.
