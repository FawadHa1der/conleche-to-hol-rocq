(** Consequences for the original LeanPort checker that use no
    set-theory parameter. In particular a finite terminating run of a
    single extra test excludes a successful check, at every fuel. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes Checker SemanticModel
  DeclarativeTyping PatternConfluence CheckerSoundness VerifyExpr VerifyTypeChecker
  VerifyEnvironment.
From Joint Require Import CheckerGuarantee CheckerRead Injectivity StratChain
  NestRun SepTruthHead SepTruthPred SepTruthSystem.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition fresh_test (x : VExpr) := VApp (vlift x) truth_var.
Definition check_bottom fuel ps e n bi :=
  check fuel [] ps empty_context e (EPi n bi (ESort LZero) (EBVar 0)).

Theorem accepted_obstruction {fuel ps e n bi} :
  check_bottom fuel ps e n bi = Accept tt ->
  exists x, read_term ps vl_empty e = Some x /\
    VHasType venv_empty (length ps) [] x strat_bottom /\
    (forall k, headRun k (fresh_test x) = None) /\
    (forall G A, ~ FTyping G x A).
Proof.
  intros h. unfold check_bottom in h.
  destruct (literal_check (VEnvSound_empty empty_injectivity)
    (VTrCtx_empty [] venv_empty ps) h) as (x & y & u & a & b & ty & t).
  pose proof (proj1 (pure_read PureConstEnv_empty b)) as r.
  change (Some strat_bottom = Some y) in r.
  injection r as <-.
  exists x. split; [exact (proj1 (pure_read PureConstEnv_empty a))|].
  split; [exact t|]. split.
  - exact (truth_diverges (truth_fresh t)).
  - intros G A w. exact (system_F_consistency w t).
Qed.

Definition reject_bottom (ps : list name) (fuel : nat) (e : expr) : bool :=
  match read_term ps vl_empty e with
  | None => true
  | Some x =>
    match headRun fuel (fresh_test x) with
    | None => false
    | Some _ => true
    end
  end.

Theorem reject_bottom_sound {fuel ps e} :
  reject_bottom ps fuel e = true ->
  forall k n bi, check_bottom k ps e n bi <> Accept tt.
Proof.
  intros r k n bi h.
  destruct (accepted_obstruction h) as [x [w [_ [d _]]]].
  unfold reject_bottom in r. rewrite w, d in r. discriminate.
Qed.

Theorem check_bottom_F {ps e G x A} :
  read_term ps vl_empty e = Some x -> FTyping G x A ->
  forall k n bi, check_bottom k ps e n bi <> Accept tt.
Proof.
  intros r H k n bi h.
  destruct (accepted_obstruction h) as [y [w [_ [_ no]]]].
  rewrite r in w; inversion w; subst. exact (no _ _ H).
Qed.

(** Use of a polymorphic argument at its own impredicative type.
    No bound on the syntax in [T] is needed. *)
Definition fid := ft_all (ft_arr (ft_var 0) (ft_var 0)).
Definition fself (T : VExpr) := VApp (VApp (VBVar 0) T) (VBVar 0).

Example fself_typed G T :
  FTyping (Some fid :: G) (fself T) fid.
Proof.
  eapply ft_app with (A:=fid).
  - change (FTyping (Some fid :: G) (VApp (VBVar 0) T) (plugF (ft_arr (ft_var 0) (ft_var 0)) fid)).
    apply ft_spec. apply ft_use. reflexivity.
  - apply ft_use. reflexivity.
Qed.

Example fself_excluded U D T :
  ~ VHasType venv_empty U [] (VLam D (fself T)) strat_bottom.
Proof.
  apply (@system_F_consistency [] _ (ft_arr fid fid) U).
  apply ft_lam. apply fself_typed.
Qed.

Print Assumptions accepted_obstruction.
Print Assumptions reject_bottom_sound.
Print Assumptions check_bottom_F.
Print Assumptions fself_excluded.
