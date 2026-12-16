(** Pool and resource preservation away from the constructor actually
    written. Only an insertion of a pool-backed row needs its own bound. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinResources
  AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaStoreReadFrame
  AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinResources
  AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaStoreReadFrame
  AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinFootprint.
Local Notation P := AguaCheckerSourceProgram.

Lemma other c d m t : Footprint c m t -> c <> d ->
  StoreReadFrame (constructorSchema d) m t.
Proof.
  intros Frame Different.
  assert (Large : (55 <= column c)%nat) by (destruct c; cbn [column]; lia).
  apply (extra_store_read_frame c d (column c)); [exact Different| | |exact Frame];
    destruct d; cbn [constructorSchema recordArray slotArray]; lia.
Qed.

Lemma arrays c m t : Footprint c m t ->
  forall u, words t (tierA 0 u) = words m (tierA 0 u).
Proof.
  intros F u. apply (extra_arrays _ _ _ _ F);
    [destruct c; discriminate|destruct c; discriminate|destruct c; discriminate|].
  intro E; apply (f_equal arr) in E. discriminate.
Qed.
Lemma top c m t : Footprint c m t -> poolTop t = poolTop m.
Proof.
  intro F. unfold poolTop. apply (extra_control _ _ _ _ F);
    intro E; apply (f_equal U) in E; destruct c; vm_compute in E; discriminate.
Qed.
Lemma saved c m t : Footprint c m t -> poolSavedTop t = poolSavedTop m.
Proof.
  intro F. unfold poolSavedTop,readWord.
  rewrite (extra_arrays _ _ _ _ F (tier0 62)); [reflexivity| | | |];
    destruct c; discriminate.
Qed.
Lemma flag c m t : Footprint c m t ->
  readWord t (tier0 1) (W 1) = readWord m (tier0 1) (W 1).
Proof.
  intro F. destruct (count_reserved _ (constructor_schema_wf c)) as [_ [_ [A B]]].
  apply (extra_control _ _ _ _ F); congruence.
Qed.

Definition Bound c t := match c with
  | CStr => NamePoolBounded t
  | CLit => LiteralPoolBounded t
  | CLevels => UniverseListPoolBounded t
  | _ => True
end.
Lemma cases (c d : constructor) : {c = d} + {c <> d}.
Proof. decide equality. Qed.

Local Opaque U W add poolTop poolIndex poolTier.
Theorem resources c m t :
  Footprint c m t -> Resources m -> Bound c t -> Resources t.
Proof.
  intros F [OK [NB [LB UB]]] B.
  pose proof (arrays _ _ _ F) as Pool.
  pose proof (top _ _ _ F) as Top.
  assert (Low : words t (tier0 0) = words m (tier0 0)) by exact (Pool (W 0)).
  assert (High : words t (Tiered 0 true) = words m (Tiered 0 true)) by exact (Pool (W 1)).
  split; [|split; [|split]].
  - unfold PoolOK,poolCapacity.
    rewrite Top,(saved _ _ _ F),(extra_control_size _ _ _ _ F),Low,High,Pool.
    exact OK.
  - destruct (cases c CStr) as [Same|Different]; [subst c; exact B|].
    pose proof (other _ _ _ _ F Different) as R.
    intros u i Tier Index. rewrite (read_frame_count _ _ _ R u Tier) in Index.
    rewrite Top,!(read_framed_field _ m t u i _ R). exact (NB _ _ Tier Index).
  - destruct (cases c CLit) as [Same|Different]; [subst c; exact B|].
    pose proof (other _ _ _ _ F Different) as R.
    intros u i Tier Index. rewrite (read_frame_count _ _ _ R u Tier) in Index.
    rewrite Top,!(read_framed_field _ m t u i _ R). exact (LB _ _ Tier Index).
  - destruct (cases c CLevels) as [Same|Different]; [subst c; exact B|].
    pose proof (other _ _ _ _ F Different) as R.
    intros u i Tier Index. rewrite (read_frame_count _ _ _ R u Tier) in Index.
    rewrite Top,!(read_framed_field _ m t u i _ R). exact (UB _ _ Tier Index).
Qed.

End AguaLPendingPinFootprint.
Print Assumptions AguaLPendingPinFootprint.other
  AguaLPendingPinFootprint.arrays
  AguaLPendingPinFootprint.top
  AguaLPendingPinFootprint.saved
  AguaLPendingPinFootprint.flag
  AguaLPendingPinFootprint.resources.
