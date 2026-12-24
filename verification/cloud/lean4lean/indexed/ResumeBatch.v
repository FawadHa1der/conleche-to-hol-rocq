(** The extension is pointwise at both budgets. It covers conversions
    for applications inside the term as well as the submitted type. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate PrefixMatch PrefixMatchBridge
  PrefixMatchAlias PrefixMatchStream BodyChecks BodyConvertedChecks
  BinderFuel LazyCompare LazyInfer LazyAdmit LazyBatch LazyChecks ResumeCompare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition run := LazyBatch.prepare ResumeCompare.route.

Theorem improves b k ds inputs out :
  preflight b k ds inputs = Some out -> run b k ds inputs = Some out.
Proof. exact (@prepare_more _ _ b k ResumeCompare.extends inputs ds out). Qed.

Theorem certified_batch b k ds tr A inputs out :
  chunks ds -> certified ds tr A -> run b k ds inputs = Some out ->
  check_declarations (S (S k)) ds inputs = Accept out /\
  chunks out /\ exists more E, length more = length inputs /\
  certified out (more ++ tr) E /\ rebuild out = Some E /\ corresponds out E /\ sound E.
Proof. apply (batch ResumeCompare.route_ok). Qed.

Definition result := entry theorem BodyChecks.fresh [alpha] delayed (term 2 true) :: env.

Example solved :
  preflight 1 10 env [proposal] = None /\
  route NormalReduction 12 env [alpha] empty_context (BinderFuel.inferred 2 true) delayed = true /\
  run 1 10 env [proposal] = Some result.
Proof. split;[exact (proj1 (proj2 (proj2 still_missing)))|split];vm_compute;reflexivity. Qed.

Theorem extension :
  check_declarations 12 env [proposal] = Accept result /\
  chunks result /\ exists tr E, length tr = 10 /\ certified result tr E /\
    rebuild result = Some E /\ corresponds result E /\ sound E.
Proof.
  destruct extended as [tr [A [size [state formed]]]].
  destruct (certified_batch formed state (proj2 (proj2 solved)))
    as (ok & blocks & more & E & len & final).
  split;[exact ok|]. split;[exact blocks|]. exists (more ++ tr),E.
  split; [now rewrite length_app,size,len|exact final].
Qed.

Print Assumptions improves.
Print Assumptions certified_batch.
Print Assumptions solved.
Print Assumptions extension.
