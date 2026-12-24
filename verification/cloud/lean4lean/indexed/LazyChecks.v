(** Reached cases and a remaining hole. An application can expose a
    pair of products whose binders still require lazy delta. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations.
From Joint Require Import Singleton LimitGate PrefixMatchAlias BodyChecks BodyConvertedChecks
  BinderFuel ConvertSweep PositiveBatch LazyCompare LazyBatch LazyLadder.
Import ListNotations.

Example trial :
  PositiveBatch.prepare 1 6 env [example ViaP 2 3 true] = None /\
  preflight 1 5 env [example ViaP 2 3 true] = None /\
  preflight 1 6 env [example ViaP 2 3 true] = Some (returned ViaP 2 3 true) /\
  preflight 1 7 env [example ViaP 2 3 false] = None /\
  admit 9 env (example ViaP 2 3 false) = Reject TypeMismatch.
Proof. repeat split;reflexivity. Qed.

(** The external signature already agrees with the inferred type.
    The comparison needed for this term occurs inside an application. *)
Definition inner := InputTheorem BodyChecks.fresh [alpha] r call.
Example inside :
  PositiveBatch.prepare 1 3 env [inner] = None /\
  preflight 1 2 env [inner] = None /\
  (exists out, preflight 1 3 env [inner] = Some out /\ admit 5 env inner = Accept out).
Proof. split;[reflexivity|]. split;[reflexivity|]. eexists;split;reflexivity. Qed.

Definition delayed := EApp (ELam NameAnon BDefault prop (header ViaP 2 0 true)) pbody.
Definition proposal := InputTheorem BodyChecks.fresh [alpha] delayed (term 2 true).
Example still_missing :
  meet 1 env [alpha] (BinderFuel.inferred 2 true) delayed = true /\
  route NormalReduction 12 env [alpha] empty_context (BinderFuel.inferred 2 true) delayed = false /\
  preflight 1 10 env [proposal] = None /\
  admit 12 env proposal = Accept (entry theorem BodyChecks.fresh [alpha] delayed (term 2 true) :: env).
Proof. repeat split;reflexivity. Qed.

Example hint_control :
  check_declarations 5 [] (sequence true 10) = Accept (output true 10) /\
  check_declarations 12 [] (sequence false 10) = Decline OutOfFuel /\
  check_declarations 13 [] (sequence false 10) = Accept (output false 10).
Proof. rewrite !LazyLadder.run. repeat split. Qed.

Print Assumptions trial.
Print Assumptions inside.
Print Assumptions still_missing.
Print Assumptions hint_control.
