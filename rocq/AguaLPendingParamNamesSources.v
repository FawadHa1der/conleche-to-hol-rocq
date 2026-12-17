(** For each newly stored persistent parameter, use the
    physical resources at its actual producer. Both typed and
    local paths are available for frontend lookup and promotion.
    No statement quantifies over unreachable insertion keys. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLArenaStoreReflag AguaLPendingPinResources AguaLPendingGraphState
  AguaLFrontEightSourceState AguaLFrontNameTable AguaLArenaNameLevelState
  AguaLPendingParamStartSources AguaLPendingParamStartPromote
  AguaLPendingParamStartTrace AguaLPendingParamStartRead
  AguaLPendingParamNamesFrame AguaLPendingParamNamesIntern
  AguaLPendingParamNamesRomPool AguaLPendingParamNamesRom
  AguaLPendingParamNamesRoutes AguaLPendingParamNamesPromote
  AguaLPendingParamNamesTyped AguaLPendingParamNamesFront.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLArenaStoreReflag AguaLPendingParamNamesRoutes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesSources.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Definition Promotion x :=
  AguaLPendingParamNamesTyped.Before (initial x) (key x) \/
  (Direct x /\ Hits x /\ Tables x).
Local Opaque AguaCheckerSourceProgram W U set64 invoke exec abiFuelM abiSz abiWords Nat.pow.
Lemma promotion k fuel h s vs t :
  Promotion (Start k fuel h (heap s)) ->
  invoke P (exec P k) "promote_n" [fuel;h] s = Ok (vs,t) ->
  Named (reflagMemory (heap t) (W 0)) (hd (W 0) vs).
Proof.
  intros [Typed|(Passed & Cached & Available)] Run.
  - exact (AguaLPendingParamNamesTyped.result _ _ _ _ _ _ Typed Run).
  - apply named. apply AguaLPendingParamNamesFrame.reflag.
    exact (AguaLPendingParamNamesPromote.result k fuel h s vs t Passed Cached Available Run).
Qed.
Lemma current x m :
  AguaLPendingPinResources.Current x m -> AguaLPendingParamNamesRomPool.Ready m.
Proof.
  intros [[Pool [Bounds _]] [y [[[Stores _ _] _] _]]].
  split;[exact Pool|]. split;[exact Bounds|]. eexists. exact Stores.
Qed.
Lemma prepared names levels lists graph m handles nameHandles levelHandles st :
  AguaLFrontEightSourceState.EightSourceState names levels lists graph m
    handles nameHandles levelHandles st ->
  AguaLPendingParamNamesRomPool.Ready m /\
  forall i, AguaLPendingParamNamesFront.Before m i.
Proof.
  intros [[Stores _ _] Pool Bound _ _ _ _ _ _ _ _ Table]. split.
  - split;[exact Pool|]. split;[exact Bound|]. exists names. exact Stores.
  - intro i. left. exists nameHandles. eexists. exact Table.
Qed.
Section Walk.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).

Local Notation Fresh := (AguaLPendingParamStartTrace.Inserted input pins).
Record Inputs : Prop := Obligations {
  front : forall k s vs t,
    At "apply_level" (Datatypes.S k) (Call [4%nat] "name_get" [Var 2]) s ->
    invoke P (exec P k) "name_get" [locals s 2] s = Ok (vs,t) ->
    Fresh "apply_level" k (hd (W 0) vs) (heap t) ->
    AguaLPendingParamNamesFront.Before (heap s) (locals s 2);
  rom : forall k s args vs t,
    At "rom_level" (Datatypes.S k)
      (Call [4%nat;3%nat] "rom_name" [Binary BAdd (Var 0) (Const (W 1))]) s ->
    evalArgs [Binary BAdd (Var 0) (Const (W 1))] s = Ok args ->
    invoke P (exec P k) "rom_name" args s = Ok (vs,t) ->
    Fresh "rom_level" k (hd (W 0) vs) (heap t) ->
    AguaLPendingParamNamesRomPool.Ready (heap s);
  promoted : forall k s vs t,
    At "pl_arm" (Datatypes.S (Datatypes.S k)) (Call [5%nat] "promote_n" [Var 0;Var 3]) s ->
    invoke P (exec P (Datatypes.S k)) "promote_n" [locals s 0;locals s 3] s = Ok (vs,t) ->
    Fresh "pi_param" k (hd (W 0) vs) (reflagMemory (heap t) (W 0)) ->
    Promotion (Start (Datatypes.S k) (locals s 0) (locals s 3) (heap s))
}.
Theorem reads : Inputs -> AguaLPendingParamStartRead.Reads input pins.
Proof.
  intros [Frontend Embedded Promoted] owner k m h Made Row.
  destruct Made as [j mem0 name Front|j mem0 name Rom|j mem0 name Promote].
  - destruct Front as (s & args & vs & t & Path & Args & Run & Heap & Value).
    subst mem0 name. cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args.
    exact (AguaLPendingParamNamesFront.read j (locals s 2) s vs t (Frontend j s vs t Path Run Row) Run).
  - destruct Rom as (s & args & vs & t & Path & Args & Run & Heap & Value).
    subst mem0 name. exact (proj2 (AguaLPendingParamNamesRom.read j args s vs t
      (Embedded j s args vs t Path Args Run Row) Run)).
  - destruct Promote as (s & vs & t & Path & Run & Heap & Value).
    subst mem0 name. exact (promotion (Datatypes.S j) (locals s 0) (locals s 3) s vs t
      (Promoted j s vs t Path Run Row) Run).
Qed.
End Walk.
End AguaLPendingParamNamesSources.
