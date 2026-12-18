(** What a successful LeanPort check guarantees in the con-leche model.
    The syntax of the actual checker endpoints is read back by [read_term].
    The target context is allowed to be open, and all named universe
    valuations and all satisfying variable valuations are quantified. *)
From Stdlib Require Import List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
From LeanPort Require Import Syntax Universes Checker SemanticModel
  DeclarativeTyping PatternConfluence CheckerSoundness VerifyExpr VerifyTypeChecker
  VerifyEnvironment.
From Joint Require Import CheckerGuarantee CheckerRead Injectivity
  SepBridge SepBridgeJudgments SepConsistency.
Import ListNotations.
Set Implicit Arguments.

Theorem checker_consistency (V : Type) (ST : SetTheory V) fuel ps e n bi l :
  check fuel [] ps empty_context e (EPi n bi (ESort l) (EBVar 0)) <> Accept tt.
Proof.
  intros h.
  destruct (literal_check (VEnvSound_empty empty_injectivity)
    (VTrCtx_empty [] venv_empty ps) h) as (x & y & u & a & b & ty & t).
  pose proof (proj1 (pure_read PureConstEnv_empty b)) as r.
  cbn [read_term] in r.
  destruct (vlevel_of_level ps l) as [v|]; [|discriminate].
  inversion r; subst.
  exact (@relative_no_empty_sort_choice V ST (length ps) x v t).
Qed.

Theorem checker_bottom (V : Type) (ST : SetTheory V) fuel ps e n bi :
  check fuel [] ps empty_context e (EPi n bi (ESort LZero) (EBVar 0)) <> Accept tt.
Proof. exact (@checker_consistency V ST fuel ps e n bi LZero). Qed.

Section Checker.
Context {V : Type} {ST : SetTheory V}.
Variable cval : Name -> (Name -> nat) -> V.
Variable E : Env.
Variable phi : Name -> nat.
Variable ps : list name.
Variable g : context.
Variable L : VLCtx.
Hypothesis ctx : VTrCtx [] venv_empty ps g L.

Local Abbreviation read := (read_term ps L).
Local Abbreviation dest := (map toCon (vl_ctx L)).
Local Abbreviation holds := (Sat cval E phi dest).
Local Abbreviation means := (Denotes cval E phi).

Theorem checker_typing fuel e t :
  check fuel [] ps g e t = Accept tt ->
  exists x y, read e = Some x /\ read t = Some y /\
    forall rho, holds rho ->
      exists a b, means rho (toCon x) a /\ means rho (toCon y) b /\ a ∈ˢ b.
Proof.
  intros h.
  destruct (literal_check (VEnvSound_empty empty_injectivity) ctx h)
    as (x & y & u & a & b & ty & txy).
  exists x,y. split; [exact (proj1 (pure_read PureConstEnv_empty a))|].
  split; [exact (proj1 (pure_read PureConstEnv_empty b))|].
  intros rho s. destruct (leanport_to_conleche cval E phi (VTrCtx_to_VCtxWF ctx) txy rho s)
    as [wx [_ [wy [_ [_ m]]]]].
  exists (interp cval E phi rho (toCon x)), (interp cval E phi rho (toCon y)).
  split; [apply Denotes_of_WellDenoted; exact wx|].
  split; [apply Denotes_of_WellDenoted; exact wy|exact m].
Qed.

Theorem checker_equality fuel e f :
  check_defeq fuel [] ps g e f = Accept tt ->
  exists x y, read e = Some x /\ read f = Some y /\
    forall rho, holds rho -> exists a, means rho (toCon x) a /\ means rho (toCon y) a.
Proof.
  intros h.
  destruct (literal_defeq (VEnvSound_empty empty_injectivity) ctx h)
    as (x & y & a & b & T & xy).
  exists x,y. split; [exact (proj1 (pure_read PureConstEnv_empty a))|].
  split; [exact (proj1 (pure_read PureConstEnv_empty b))|].
  intros rho s. destruct (leanport_to_conleche cval E phi (VTrCtx_to_VCtxWF ctx) xy rho s)
    as [wx [wy [_ [_ [eq _]]]]].
  exists (interp cval E phi rho (toCon x)).
  split; [apply Denotes_of_WellDenoted; exact wx|].
  rewrite eq. apply Denotes_of_WellDenoted; exact wy.
Qed.
End Checker.

Print Assumptions checker_consistency.
Print Assumptions checker_bottom.
Print Assumptions checker_typing.
Print Assumptions checker_equality.
