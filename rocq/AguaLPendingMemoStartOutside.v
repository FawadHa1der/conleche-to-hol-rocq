(** The putter, clearer, sl_memo and eight level-parameter
    helpers form an inner call region. Its only entry from the
    remaining procedures is inst_lp_core. Recheck this closure
    on the whole generated source program. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaCheckerSourceProgram
  AguaLPendingMemoStartInduction AguaLPendingMemoStartBounds AguaLPendingMemoStartCore
  AguaLPendingTempReplacementCode.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingMemoStartInduction AguaLPendingMemoStartBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoStartOutside.
Local Notation P := AguaCheckerSourceProgram.

Definition outside name := allowed name &&
  negb (modifies name || AguaLPendingTempReplacementCode.carry name || String.eqb name "sl_memo").
Definition entry name := String.eqb name "inst_lp_core".
Lemma outside_checked : Static outside entry.
Proof. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Lemma exceptional : Exceptional entry Stale.
Proof.
  intros name k args s vs t Pick. unfold entry in Pick. apply String.eqb_eq in Pick.
  subst name. exact (AguaLPendingMemoStartCore.core k args s vs t).
Qed.
Theorem stale name k args s vs t : outside name = true ->
  invoke P (exec P k) name args s = Ok (vs,t) ->
  Stale (heap s) -> Stale (heap t).
Proof.
  exact (invoke_safe outside entry Stale name k args s vs t outside_checked retained exceptional).
Qed.
End AguaLPendingMemoStartOutside.
