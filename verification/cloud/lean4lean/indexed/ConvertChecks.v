(** Strength and limits of prediction. The call to polymorphic identity
    needs a domain comparison under the binder. The declared result then
    needs a different comparison with the type synthesized for the body. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate LimitDecl
  PrefixMatch PrefixMatchBridge PrefixMatchAlias PrefixMatchStream
  BodyCalc BodyAdmission BodyStream BodyChecks BodyConvertedChecks BodyBoundary
  ConvertSweep ConvertGrade ConvertAdmission ConvertStream.
Import ListNotations.

Definition sigty := EPi NameAnon BDefault pbody (wrap pbody).
Definition funval := ELam NameAnon BDefault pbody (EApp op (EBVar 0)).
Definition inner := InputTheorem BodyChecks.fresh [alpha] sigty funval.
Definition result := entry theorem BodyChecks.fresh [alpha] sigty funval :: env.
Definition actions := test 2 ++ map (plain 2) BodyConvertedChecks.aliases ++ [plain 8 inner].

Theorem through :
  forecast 1 env beta_claim = Some (entry theorem BodyChecks.fresh [alpha] (wrap pbody) arg :: env) /\
  grade expr_eqb env [alpha] [] funval = None /\
  forecast 0 env inner = None /\ forecast 1 env inner = Some result /\
  preflight 1 [] actions = Some result /\ process [] actions = Accept result.
Proof. repeat split;reflexivity. Qed.

Theorem reflected :
  exists tr E, length tr = 10 /\ certified result tr E /\ chunks result /\
    rebuild result = Some E /\ corresponds result E /\ sound E.
Proof. exact (proj2 (@ConvertStream.accepted 1 actions result result eq_refl eq_refl)). Qed.

(** A raw comparator can erase a badly typed argument, including in
    the very first sweep. This does not justify type transport. *)
Definition erased := EApp (ELam NameAnon BDefault prop pbody) arg.
Definition forged := InputTheorem BodyChecks.fresh [alpha] erased arg.

Theorem erasure :
  meet 1 env [alpha] erased pbody = true /\
  grade (meet 1 env [alpha]) env [alpha] [] erased = None /\
  forecast 1 env forged = None /\ admit 10 env forged = Reject TypeMismatch.
Proof. repeat split;reflexivity. Qed.

(** Substituting a lambda into function position requires another pass. *)
Definition use := EApp
  (ELam NameAnon BDefault (EPi NameAnon BDefault prop prop) (EApp (EBVar 0) r))
  (ELam NameAnon BDefault prop (EBVar 0)).
Definition delayed := InputTheorem BodyChecks.fresh [alpha] use arg.
Definition delayed_out := entry theorem BodyChecks.fresh [alpha] use arg :: env.

Theorem two_passes :
  meet 1 env [alpha] use pbody = false /\
  meet 2 env [alpha] use pbody = true /\
  forecast 1 env delayed = None /\ forecast 2 env delayed = Some delayed_out /\
  admit 12 env delayed = Accept delayed_out.
Proof. repeat split;reflexivity. Qed.

Print Assumptions through.
Print Assumptions reflected.
Print Assumptions erasure.
Print Assumptions two_passes.
