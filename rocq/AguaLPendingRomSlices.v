(** Slice arguments for the three pool-backed constructors. The exact
    stored offsets and lengths follow from the reached reader prefixes.
    Adapted from AguaLPendingPinScope and AguaLPendingPinReach. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinResources
  AguaLPendingPinScope AguaLPendingPinReach AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinResources AguaLPendingPinScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.

Module AguaLPendingRomSlices.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke U W.

Definition Decoder (root:string) :=
  root = "rom_name" \/ root = "rom_level" \/ root = "rom_expr".

Lemma ordinary_decoder root : Decoder root -> ordinary root = true.
Proof. intros [->|[->| ->]]; reflexivity. Qed.
Lemma ready_decoder root initial actual : Decoder root -> Ready root initial actual.
Proof. intros [->|[->| ->]]; (split; [reflexivity|intros _; exact I]). Qed.

Theorem restrict root fuel actual initial owner n c s :
  Decoder root -> Reach root fuel actual initial owner n c s -> AtFuel n c s.
Proof.
  intros Root Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact I|].
    exact (AguaLPendingPinReach.bodies root fd k initial actual (ready_decoder _ _ _ Root) Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (usual k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (AguaLPendingPinReach.bodies f fd j (heap s) values (IH values Args) Lookup).
Qed.

Theorem reached root fuel actual initial owner k outputs f args s values :
  Decoder root -> Reach root fuel actual initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> Ready f (heap s) values.
Proof.
  intros Root Path Args. exact (restrict _ _ _ _ _ _ _ _ Root Path values Args).
Qed.

Theorem lit_push_bound root fuel actual initial owner k outputs args s tail :
  Decoder root -> Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "lit_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) -> Resources (heap s) ->
  Slice (heap s) tail.
Proof.
  intros Root Path Args Live.
  exact (proj2 (reached _ _ _ _ _ _ _ _ _ _ _ Root Path Args) (AguaLPendingPinReach.storage _ Live)).
Qed.

Theorem ls_push_bound root fuel actual initial owner k outputs args s tail :
  Decoder root -> Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "ls_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) -> Resources (heap s) ->
  Slice (heap s) tail.
Proof.
  intros Root Path Args Live.
  exact (proj2 (reached _ _ _ _ _ _ _ _ _ _ _ Root Path Args) (AguaLPendingPinReach.storage _ Live)).
Qed.

Theorem nstr_push_bound root fuel actual initial owner k outputs args s tail :
  Decoder root -> Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "nstr_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) -> Resources (heap s) ->
  Slice (heap s) (tl tail).
Proof.
  intros Root Path Args Live.
  exact (proj2 (reached _ _ _ _ _ _ _ _ _ _ _ Root Path Args) (AguaLPendingPinReach.storage _ Live)).
Qed.



End AguaLPendingRomSlices.
Print Assumptions AguaLPendingRomSlices.lit_push_bound AguaLPendingRomSlices.ls_push_bound
  AguaLPendingRomSlices.nstr_push_bound.
