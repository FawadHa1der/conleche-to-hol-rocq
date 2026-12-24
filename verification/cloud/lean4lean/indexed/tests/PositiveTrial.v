From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations.
From Joint Require Import LimitGate BodyChecks BodyConvertedChecks BinderFuel PositiveBatch PositiveCompare ConvertSweep.
Import ListNotations.
Example lazy_delta_gap :
 meet 1 env [alpha] (inferred 2 true) (header ViaP 2 3 true) = true /\
 PositiveCompare.route NormalReduction 8 env [alpha] empty_context (inferred 2 true)
 (header ViaP 2 3 true) = false /\
 prepare 1 6 env [example ViaP 2 3 true] = None /\
 admit 8 env (example ViaP 2 3 true) = Accept (returned ViaP 2 3 true).
Proof. repeat split;reflexivity. Qed.
Print Assumptions lazy_delta_gap.
