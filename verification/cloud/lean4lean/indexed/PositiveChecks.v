(** Regression tests, with acceptance and history obtained from
    preparation alone. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import SingletonBridge PrefixMatch PrefixMatchBridge PrefixMatchAlias
  PrefixMatchStream BodyStream ConvertSweep ExposeChecks AutoBatch AutoChecks
  PositiveCompare PositiveInfer PositiveAdmit PositiveBatch.
Import ListNotations.
Set Implicit Arguments.

Theorem boxed_stream :
  AutoBatch.prepare 6 [] full = None /\
  prepare 0 6 [] full = None /\
  prepare 1 6 [] full = Some target /\
  check_declarations 8 [] full = Accept target /\
  chunks target /\ exists tr E, length tr = 3 /\
    certified target tr E /\ rebuild target = Some E /\ corresponds target E /\ sound E.
Proof.
  do 3 (split;[reflexivity|]).
  exact (@from_empty 1 6 full target eq_refl).
Qed.

(** Use the beta version as a submitted signature and the plain
    implementation as the body, then reverse the roles. *)
Definition crossed ty e := firstn 2 inputs ++ [decl nF ty e].
Definition dst ty e := extend nF ty e :: prefix.

Theorem boundary :
  prepare 0 8 [] (crossed ExposeChecks.boxed_header ExposeChecks.body) = None /\
  prepare 0 8 [] (crossed ExposeChecks.header boxed) = None /\
  prepare 1 8 [] (crossed ExposeChecks.boxed_header ExposeChecks.body) =
    Some (dst ExposeChecks.boxed_header ExposeChecks.body) /\
  prepare 1 8 [] (crossed ExposeChecks.header boxed) =
    Some (dst ExposeChecks.header boxed).
Proof. repeat split;reflexivity. Qed.

(** The boxed signature is propositional. The universe abbreviation
    itself is not. A repeated definition violates freshness. *)
Theorem controls :
  prepare 1 6 [] (firstn 2 inputs ++ [InputTheorem nF [] boxed_header boxed]) =
    Some (entry theorem nF [] boxed_header boxed :: prefix) /\
  prepare 1 6 [] [InputTheorem nU [] (ESort ExposeChecks.one) (ESort LZero)] = None /\
  check_declarations 8 [] [InputTheorem nU [] (ESort ExposeChecks.one) (ESort LZero)] =
    Reject MalformedDeclaration /\
  prepare 1 6 [] (full ++ [ExposeChecks.last]) = None /\
  check_declarations 8 [] (full ++ [ExposeChecks.last]) = Reject DuplicateDeclaration /\
  prepare 1 2 [] history = Some ds.
Proof. repeat split;reflexivity. Qed.

Print Assumptions boxed_stream.
Print Assumptions boundary.
Print Assumptions controls.
