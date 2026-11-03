(** The complete source core recursion, including the eager and hereditary
    infer-only lanes. Calls are generalized over environments; at each entry
    the same environment is passed throughout, as in the source's fixed-env
    record. Error display strings are normalized to their internal category.
    This is the executable replacement core; its semantic invariant and
    frontend integration must be proved before it replaces the legacy core. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference CoreDefEq.
Import ListNotations.
Unset Implicit Arguments.
Module CoreKnot.
Import BlockInstallation CoreReduction.
Fixpoint coreKnot mode (wrap : Calls -> Calls) fuel : Calls := match fuel with
  | 0 => mkCalls
      (fun _ _ _ _ => fail Internal CoreWhnfLoopFuel)
      (fun _ _ _ => fail Internal CoreWhnfLoopFuel)
      (fun _ _ _ => fail Internal CoreWhnfLoopFuel)
      (fun _ _ _ _ => fail Internal CoreWhnfLoopFuel)
      (fun _ _ _ _ => fail Internal CoreWhnfLoopFuel)
      (fun _ _ _ => fail Internal CoreWhnfLoopFuel)
  | S fuel => wrap (mkCalls
      (fun cheap env depth e => whnfCoreBody mode (coreKnot mode wrap fuel) env cheap depth e)
      (fun env depth e => whnfBody (coreKnot mode wrap fuel) env depth e)
      (fun env depth e => CoreInference.inferBody (coreKnot mode wrap fuel) env depth e)
      (fun env depth a b => CoreDefEq.defeqBody mode (coreKnot mode wrap fuel) env depth a b)
      (fun env depth a b => CoreDefEq.defeqBody (CoreDefEq.toEager mode)
        (coreKnot (CoreDefEq.toEager mode) wrap fuel) env depth a b)
      (fun env depth e => CoreInference.inferBodyIO (ioView (coreKnot mode wrap fuel)) env depth e)) end.
Definition pureKnot mode fuel := coreKnot mode (fun r => r) fuel.
Definition checkFuel := Nat.pow 2 62.
Definition core mode := pureKnot mode checkFuel.
Definition opsAt mode fuel := checkerOps (pureKnot mode fuel).
Definition coreOps mode := opsAt mode checkFuel.

Theorem eager_slot : forall mode fuel env depth a b,
  defeqE (pureKnot mode (S fuel)) env depth a b =
  CoreDefEq.defeqBody (CoreDefEq.toEager mode)
    (pureKnot (CoreDefEq.toEager mode) fuel) env depth a b.
Proof. reflexivity. Qed.
Theorem hereditary_io_slot : forall mode fuel env depth e,
  inferIO (pureKnot mode (S fuel)) env depth e =
  CoreInference.inferBodyIO (ioView (pureKnot mode fuel)) env depth e.
Proof. reflexivity. Qed.
Theorem io_let_calls_io : forall mode fuel env depth ty v b,
  inferIO (pureKnot mode (S fuel)) env depth (ELet ty v b) =
  inferIO (pureKnot mode fuel) env depth (instantiate1 b v 0).
Proof. reflexivity. Qed.
Theorem io_lambda_calls_io : forall mode fuel env depth ty b,
  inferIO (pureKnot mode (S fuel)) env depth (ELam ty b) =
  (bt <- inferIO (pureKnot mode fuel) env (S depth) (instantiate1 b (EFVar depth ty) 0) ;;
    ret (EForall ty (abstract1 bt depth 0))).
Proof. reflexivity. Qed.
Theorem zero_fuel_never_infers : forall mode env depth e T,
  infer (pureKnot mode 0) env depth e <> ret T.
Proof. discriminate. Qed.
Theorem zero_fuel_never_accepts_defeq : forall mode env depth a b,
  defeq (pureKnot mode 0) env depth a b <> ret true.
Proof. discriminate. Qed.
Theorem core_sort : forall mode fuel env depth u,
  infer (pureKnot mode (S fuel)) env depth (ESort u) = ret (ESort (LSucc u)).
Proof. reflexivity. Qed.
Example io_let_ignores_unchecked_annotation : forall mode env,
  inferIO (pureKnot mode 2) env 0 (ELet (EBVar 99) (EBVar 88) (ESort LZero)) =
  ret (ESort (LSucc LZero)).
Proof. reflexivity. Qed.
Example full_let_checks_annotation : forall mode env,
  infer (pureKnot mode 2) env 0 (ELet (EBVar 99) (EBVar 88) (ESort LZero)) =
  fail Unsupported CoreReductionUnsupported.
Proof. reflexivity. Qed.
End CoreKnot.
Print Assumptions CoreKnot.hereditary_io_slot.
Print Assumptions CoreKnot.full_let_checks_annotation.
