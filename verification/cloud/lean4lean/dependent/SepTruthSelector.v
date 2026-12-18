(** At the actual checker interface, successful polymorphic choice
    forces the supplied level to be zero under every *named* valuation,
    with arbitrary parameter lists, including repeated names. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes Checker SemanticModel
  DeclarativeTyping PatternConfluence CheckerSoundness VerifyExpr VerifyTypeChecker
  VerifyEnvironment.
From Joint Require Import CheckerGuarantee CheckerRead Injectivity SepTruthPositive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem selector_accepted {fuel ps e n bi l} :
  check fuel [] ps empty_context e (EPi n bi (ESort l) (EBVar 0)) = Accept tt ->
  forall rho, level_eval rho l = 0.
Proof.
  intros h rho.
  destruct (literal_check (VEnvSound_empty empty_injectivity)
    (VTrCtx_empty [] venv_empty ps) h) as (x & y & u & a & b & ty & t).
  pose proof (proj1 (pure_read PureConstEnv_empty b)) as r.
  cbn [read_term] in r. destruct (vlevel_of_level ps l) as [v|] eqn:k; [|discriminate].
  inversion r; subst.
  rewrite <- (@named_eval rho ps l v k).
  exact (@selector_prop_only (length ps) x v t (map rho ps)).
Qed.

Theorem selector_positive {l} (rho : name -> nat) :
  level_eval rho l <> 0 ->
  forall fuel ps e n bi,
    check fuel [] ps empty_context e (EPi n bi (ESort l) (EBVar 0)) <> Accept tt.
Proof. intros h fuel ps e n bi H. exact (h (selector_accepted H rho)). Qed.

Corollary selector_successor fuel ps e n bi l :
  check fuel [] ps empty_context e (EPi n bi (ESort (LSucc l)) (EBVar 0)) <> Accept tt.
Proof.
  intros h. discriminate (selector_accepted h (fun _ => 0)).
Qed.

Corollary selector_param fuel ps e n bi p :
  check fuel [] ps empty_context e (EPi n bi (ESort (LParam p)) (EBVar 0)) <> Accept tt.
Proof.
  intros h. discriminate (selector_accepted h (fun _ => 1)).
Qed.

Print Assumptions selector_accepted.
Print Assumptions selector_positive.
Print Assumptions selector_successor.
Print Assumptions selector_param.
