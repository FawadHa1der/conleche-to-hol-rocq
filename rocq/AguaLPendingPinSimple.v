(** Literal, bvar, both triple and all three packed constructor
    insertions. The existing checked append prefixes supply capacity and
    memory, and both growth alternatives preserve all record words. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLPendingPinWrites
  AguaLArenaWordPushPrefix AguaLArenaPackedPushPrefix
  AguaLArenaLiteralPushPrefix AguaLArenaTriplePushPrefix
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLPendingPinWrites
  AguaLArenaWordPushPrefix AguaLArenaPackedPushPrefix
  AguaLArenaLiteralPushPrefix AguaLArenaTriplePushPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinSimple.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec.
Lemma lit_push : Writes CLit.
Proof.
  intros k tail m r t Run.
  destruct (literal_push_prefix (W 0) P (exec P k) (post CLit)
    (State m (localsInit (W 0 :: tail))) r t Run)
    as (mid & Mem & _ & _ & Room & Tail).
  exact (AguaLPendingPinRecord.append CLit k (post CLit) mid r t m
    (written CLit tail) _ _ Mem Room (length CLit tail (or_introl eq_refl))
    (safe CLit (or_introl eq_refl)) Tail).
Qed.

Lemma app_push : Writes CApp.
Proof.
  intros k tail m r t Run.
  destruct (packed_push_prefix P (exec P k) (constructorSchema CApp)
    (W 1073741824) (post CApp)
    (State m (localsInit (W 0 :: tail))) r t (constructor_schema_wf CApp) eq_refl eq_refl Run)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  exact (AguaLPendingPinRecord.append CApp k (post CApp) mid r t m
    (written CApp tail) _ _ Mem Room (length CApp tail (or_introl eq_refl))
    (safe CApp (or_introl eq_refl)) Tail).
Qed.

Lemma letE_push : Writes CLet.
Proof.
  intros k tail m r t Run.
  destruct (triple_push_prefix TLet P (exec P k) (post CLet)
    (State m (localsInit (W 0 :: tail))) r t Run)
    as (mid & Mem & _ & _ & Room & Tail).
  exact (AguaLPendingPinRecord.append CLet k (post CLet) mid r t m
    (written CLet tail) _ _ Mem Room (length CLet tail (or_introl eq_refl))
    (safe CLet (or_introl eq_refl)) Tail).
Qed.

Lemma bvar_push : Writes CBVar.
Proof.
  intros k tail m r t Run.
  destruct (word_push_prefix P (exec P k) (constructorSchema CBVar) (post CBVar)
    (State m (localsInit (W 0 :: tail))) r t (constructor_schema_wf CBVar) eq_refl Run)
    as (mid & Mem & _ & _ & _ & _ & Room & Tail).
  exact (AguaLPendingPinRecord.append CBVar k (post CBVar) mid r t m
    (written CBVar tail) _ _ Mem Room (length CBVar tail (or_introl eq_refl))
    (safe CBVar (or_introl eq_refl)) Tail).
Qed.

Lemma lam_push : Writes CLam.
Proof.
  intros k tail m r t Run.
  destruct (packed_push_prefix P (exec P k) (constructorSchema CLam)
    (W 67108864) (post CLam)
    (State m (localsInit (W 0 :: tail))) r t (constructor_schema_wf CLam) eq_refl eq_refl Run)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  exact (AguaLPendingPinRecord.append CLam k (post CLam) mid r t m
    (written CLam tail) _ _ Mem Room (length CLam tail (or_introl eq_refl))
    (safe CLam (or_introl eq_refl)) Tail).
Qed.

Lemma forall_push : Writes CForall.
Proof.
  intros k tail m r t Run.
  destruct (packed_push_prefix P (exec P k) (constructorSchema CForall)
    (W 67108864) (post CForall)
    (State m (localsInit (W 0 :: tail))) r t (constructor_schema_wf CForall) eq_refl eq_refl Run)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  exact (AguaLPendingPinRecord.append CForall k (post CForall) mid r t m
    (written CForall tail) _ _ Mem Room (length CForall tail (or_introl eq_refl))
    (safe CForall (or_introl eq_refl)) Tail).
Qed.

Lemma proj_push : Writes CProj.
Proof.
  intros k tail m r t Run.
  destruct (triple_push_prefix TProj P (exec P k) (post CProj)
    (State m (localsInit (W 0 :: tail))) r t Run)
    as (mid & Mem & _ & _ & Room & Tail).
  exact (AguaLPendingPinRecord.append CProj k (post CProj) mid r t m
    (written CProj tail) _ _ Mem Room (length CProj tail (or_introl eq_refl))
    (safe CProj (or_introl eq_refl)) Tail).
Qed.


End AguaLPendingPinSimple.
Print Assumptions AguaLPendingPinSimple.lit_push
  AguaLPendingPinSimple.app_push
  AguaLPendingPinSimple.letE_push
  AguaLPendingPinSimple.bvar_push
  AguaLPendingPinSimple.lam_push
  AguaLPendingPinSimple.forall_push
  AguaLPendingPinSimple.proj_push.
