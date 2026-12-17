(** Specialize the memo sort probe argument to both
    name caches. A hit excludes header aliases without assuming
    an abstract memo relation or region arithmetic. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
  AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
  AguaLArenaMemoProbe AguaLArenaMemoProbeHit.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesProbe.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Definition schema := MemoSchema 146 (W 140).
Lemma find_code : lookup P "pn_find" = Some (exactMemoFind schema).
Proof. change (lookup P "pn_find" = Some AguaCheckerSourceFn1310). reflexivity. Qed.
Definition Live schema m slot :=
  mul slot (W 4) <> W 0 /\ memoSlotStamp schema m slot = memoStamp schema m /\
  memoKey2 schema m slot = W 0.
Lemma zero : U (W 0) = 0. Proof. reflexivity. Qed.
Lemma second : add (W 0) (W 2) = W 2. Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add mul ld64 run exec invoke X64Words.eqb.
Lemma probe schema m key slot steps :
  memoFindModel schema m key (W 0) = [W 1;slot;steps] ->
  Live schema m slot /\ memoKey1 schema m slot = key.
Proof.
  intro Hit. assert (Size : 0 < U (memoCount schema m)).
  { pose proof (U_range (memoCount schema m)).
    destruct (Z.eq_dec (U (memoCount schema m)) 0) as [Zero|Nonzero]; [|lia].
    unfold memoFindModel in Hit. rewrite memo_probe_full in Hit; [discriminate|].
    rewrite Zero. exact (proj1 (U_range _)). }
  unfold memoFindModel in Hit.
  destruct (memo_probe_hit (words m (tier0 (memoArray schema))) key (W 0) (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome key (W 0) (memoCount schema m)) (W 0)
    slot steps (memo_home_bounded _ _ _ Size) Hit)
    as (j & Inside & Slot & Depth & Stamp & Key1 & Key2).
  subst slot. unfold memoProbeWord in Stamp. rewrite add_zero in Stamp.
  set (slot := add (memoBase schema m) j) in *.
  change (memoSlotStamp schema m slot = memoStamp schema m) in Stamp.
  change (memoKey2 schema m slot = W 0) in Key2.
  split;[|exact Key1]. split;[|exact (conj Stamp Key2)]. intro Alias.
  unfold memoSlotStamp in Stamp. rewrite Alias in Stamp.
  unfold memoKey2 in Key2. rewrite Alias,second in Key2.
  unfold memoCount in Size. rewrite Stamp,X64Words.eqb_refl in Size.
  change (0 < U (readWord m (tier0 (memoArray schema)) (W 2))) in Size.
  rewrite Key2,zero in Size. lia.
Qed.

Definition find := Call [2%nat;3%nat;4%nat] "pn_find" [Var 1;Const (W 0)].
Definition test := Compare Ne (Var 2) (Const (W 0)).
Lemma selected k s t :
  step P (exec P k) find s = Ok (Normal,t) ->
  evalC test t = Ok true ->
  heap t = heap s /\ Live schema (heap s) (locals t 3) /\
    memoKey1 schema (heap s) (locals t 3) = locals s 1.
Proof.
  intros Run Guard. unfold find in Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & vs & u & Args & Call & Last).
  change (Ok [locals s 1;W 0] = Ok xs) in Args. injection Args as Eq. subst xs.
  destruct (memo_find_invoke P "pn_find" schema k s _ _ vs u find_code Call)
    as (Model & Same & Nonempty). subst u t vs.
  unfold memoFindModel in Nonempty,Guard |- *.
  destruct (memo_probe_outcome (words (heap s) (tier0 (memoArray schema))) (locals s 1) (W 0)
    (memoStamp schema (heap s)) (memoBase schema (heap s)) (memoCount schema (heap s))
    (memoHome (locals s 1) (W 0) (memoCount schema (heap s))) (W 0))
    as [Empty|(slot & steps & [Miss|Hit])].
  - contradiction (Nonempty Empty).
  - rewrite Miss in Guard.
    change (Ok (negb (X64Words.eqb (W 0) (W 0))) = Ok true) in Guard.
    rewrite X64Words.eqb_refl in Guard. discriminate.
  - rewrite Hit. exact (conj eq_refl (probe schema (heap s) (locals s 1) slot steps Hit)).
Qed.
End AguaLPendingParamNamesProbe.
