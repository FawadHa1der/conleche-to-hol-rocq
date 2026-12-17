(** The ROM pool writer, promotion memo and conditional low
    pool copy all preserve name parent links. No equality of
    string bytes is needed for existential readability. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLProtectedArray AguaLProtectedControlCell AguaLPendingNameFrame
  AguaLArenaStoreReflag.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaStoreReflag.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesFrame.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Definition helpers f := existsb (String.eqb f)
  ["rom_put";"rom_u64";"pool_copy0";"pool_alloc0";"pn_find";"pn_put"].
Definition arrays := 33%nat :: AguaLPendingNameFrame.arrays.
Definition cells := AguaLPendingNameFrame.cells.
Lemma arrays_ok : forallb (fun n => arrayProgramSafeb n helpers P) arrays = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cells_ok : forallb (fun w => controlProgramSafeb w helpers P) cells = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke W U set64.
Lemma intact k f xs s vs t :
  helpers f = true -> invoke P (exec P k) f xs s = Ok (vs,t) ->
  AguaLPendingNameFrame.Frame (heap s) (heap t) /\
  words (heap t) (tierA 33 (W 0)) = words (heap s) (tierA 33 (W 0)).
Proof.
  intros Allowed Run.
  pose proof arrays_ok as A. pose proof cells_ok as B.
  rewrite forallb_forall in A,B.
  assert (Each : forall a, In (arr a) arrays -> words (heap t) a = words (heap s) a).
  { intros a Member. exact (call_array_preserved (arr a) helpers P k f xs s vs t
      (array_program_closed _ _ _ (A (arr a) Member)) Allowed Run a eq_refl). }
  split;[split|].
  - intros a InArray. exact (Each a (or_intror InArray)).
  - intros w InCells. exact (call_control_preserved w helpers P k f xs s vs t
      (control_program_closed _ _ _ (B w InCells)) Allowed Run).
  - exact (Each (tierA 33 (W 0)) (or_introl eq_refl)).
Qed.
Lemma readable k f xs s vs t h :
  helpers f = true -> invoke P (exec P k) f xs s = Ok (vs,t) ->
  Named (heap s) h -> Named (heap t) h.
Proof.
  intros Allowed Run.
  exact (AguaLPendingNameFrame.readable _ _ _ (proj1 (intact _ _ _ _ _ _ Allowed Run))).
Qed.
Lemma links k f xs s vs t :
  helpers f = true -> invoke P (exec P k) f xs s = Ok (vs,t) ->
  Names (heap s) (heap t).
Proof.
  intros Allowed Run. destruct (intact _ _ _ _ _ _ Allowed Run) as [Keep A].
  assert (Counts : forall c, In c [CAnon;CStr;CNum] ->
    count (constructorSchema c) (heap t) (W 0) = count (constructorSchema c) (heap s) (W 0)).
  { intros c Member. exact (AguaLPendingNameFrame.count_same _ _ _ 0 Keep Member ltac:(lia)). }
  split.
  - refine (proj1 (fixed CAnon _ _ (Counts CAnon (or_introl eq_refl)) _)).
    intro i. unfold Head,field,readWord. cbn [constructorSchema recordArray]. now rewrite A.
  - split.
    + exact (proj1 (fixed CStr _ _ (Counts CStr (or_intror (or_introl eq_refl)))
        (fun i => AguaLPendingNameFrame.parent_same _ _ CStr (W 0) i Keep
          (or_intror (or_introl eq_refl))))).
    + exact (proj1 (fixed CNum _ _ (Counts CNum (or_intror (or_intror (or_introl eq_refl))))
        (fun i => AguaLPendingNameFrame.parent_same _ _ CNum (W 0) i Keep
          (or_intror (or_intror (or_introl eq_refl)))))).
Qed.
Lemma keep k f xs s vs t h :
  helpers f = true -> invoke P (exec P k) f xs s = Ok (vs,t) ->
  Chain (heap s) h -> Chain (heap t) h.
Proof. intros Good Call. exact (extend _ _ _ (links _ _ _ _ _ _ Good Call)). Qed.
Lemma reflag m w h : Chain m h -> Chain (reflagMemory m w) h.
Proof.
  apply (extend m). assert (Each : forall c, Grows c m (reflagMemory m w)).
  { intro c. exact (proj1 (fixed c m (reflagMemory m w)
      (reflag_count _ m w (W 0) (constructor_schema_wf c) (or_introl eq_refl))
      (fun i => reflag_field _ m w (W 0) i (W 0) (constructor_schema_wf c)))). }
  exact (conj (Each CAnon) (conj (Each CStr) (Each CNum))).
Qed.
End AguaLPendingParamNamesFrame.
