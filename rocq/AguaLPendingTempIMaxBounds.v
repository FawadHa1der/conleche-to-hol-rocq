(** Direct handle bounds for successful intern_imax. The successful
    guard supplies both input widths. Hit bounds come from the raw
    packed-key probe. The proof follows the packed interner and the
    binary probe readback lemmas. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPackKey
  AguaLArenaHandleTagTable AguaLArenaPairColumnPushInvoke
  AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPackedInternCode
  AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare AguaLArenaPackedInternControl
  AguaLArenaPackedInternFind AguaLArenaPairLevelInternPush AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLPendingLevelIMax AguaLPendingTempParamBounds AguaLPendingTempHandles AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPackKey
  AguaLArenaHandleTagTable AguaLArenaPairColumnPushInvoke
  AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPackedInternCode
  AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare AguaLArenaPackedInternControl
  AguaLArenaPackedInternFind AguaLArenaPairLevelInternPush AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempIMaxBounds.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingLevelIMax.
Local Opaque AguaCheckerSourceProgram U W.
Lemma probe_imax m t a b :
  keyedProbe 13 m t (fnvPair a b) (packKey a b) =
  storeProbe (constructorSchema CIMax) m t (fun _=>true) true (packKey a b) (fnvPair a b).
Proof. unfold keyedProbe,storeProbe. reflexivity. Qed.
Local Opaque keyedProbe.
Local Notation fits := AguaLPendingTempParamBounds.fits.
Lemma count_bound m t tb :
  PairTier word LevelKind (constructorSchema CIMax) (packedFieldLow (constructorSchema CIMax))
    (packedFieldHigh (constructorSchema CIMax)) fnvPair m t tb ->
  U (count (constructorSchema CIMax) m t) <= 67108864.
Proof. intros [Count [Cap _]]. rewrite Count. exact Cap. Qed.
Lemma hit m t tb i a b j d :
  PairTier word LevelKind (constructorSchema CIMax) (packedFieldLow (constructorSchema CIMax))
    (packedFieldHigh (constructorSchema CIMax)) fnvPair m t tb ->
  TierLayout (constructorSchema CIMax) m t ->
  [W 1;i;j;d] = keyedProbe 13 m t (fnvPair a b) (packKey a b) ->
  U i <= 67108864.
Proof.
  intros Rel Layout Probe. symmetry in Probe.
  rewrite probe_imax in Probe.
  set (schema:=constructorSchema CIMax) in *.
  assert (Index:U i<nodeCapacity schema).
  { exact (proj2 (store_probe_hit_index_bounds (word*word) word LevelKind schema pairEq
      (fun m t i key=>packedFieldLow schema m t i=fst key /\ packedFieldHigh schema m t i=snd key)
      (fun m t i=>fnvPair (packedFieldLow schema m t i) (packedFieldHigh schema m t i))
      (fun m t i key=>U (packedFieldLow schema m t i)<4294967296 /\ U (packedFieldHigh schema m t i)<4294967296 /\
        key=packKey (packedFieldLow schema m t i) (packedFieldHigh schema m t i)) m t
      tb (fun _=>true) true (packKey a b) (fnvPair a b) i j d Rel Layout Probe)). }
  apply Z.lt_le_incl. exact Index.
Qed.
Theorem scratch_low p fuel findName pushName sb s persistent scratch r final :
  U sb <= 2415919104 -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  Low (locals s 0) -> Low (locals s 1) ->
  PackedColumnStore word LevelKind (constructorSchema CIMax) 57 (W 0) (fun z=>z) fnvPair (heap s) true persistent scratch ->
  lookup p findName=Some (exactKeyedFind 13 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema CIMax) 57 arenaTagTable) ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ Low value.
Proof.
  intros SB Hash A B Store Find Push Run.
  pose proof (proj1 Store) as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema CIMax) p fuel findName (W 1) s
    scratch signal mid Hash A B Find Scratch Layout1 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split;[reflexivity|]. exact (fits _ _ SB (hit _ _ _ _ _ _ _ _ Scratch Layout1 Probe)).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 13 (heap ready) (W 1) (fnvPair (locals ready 0) (locals ready 1))
        (packKey (locals ready 0) (locals ready 1))=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct (pair_level_push_call_scratch LevelKind (constructorSchema CIMax) 57 arenaTagTable p fuel pushName ready
      true persistent scratch d signal after (pairHasParam arenaTagTable (heap ready) (locals ready 0) (locals ready 1))
      (constructor_schema_wf CIMax) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      A B Store MissProbe eq_refl Push Allocated) as [Signal [Count _]].
    subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 5)); split;[reflexivity|]. rewrite Count. exact (fits _ _ SB (count_bound _ _ _ Scratch)).
Qed.
Theorem body_low p fuel findName pushName pb sb s on persistent scratch r final :
  U pb <= 2415919104 -> U sb <= 2415919104 ->
  PackedColumnStore word LevelKind (constructorSchema CIMax) 57 (W 0) (fun z=>z) fnvPair (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 13 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema CIMax) 57 arenaTagTable) ->
  step p (exec p fuel) (pairLevelInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ Low value.
Proof.
  intros PB SB Store Find Push Run.
  pose proof (proj1 Store) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  destruct (pair_level_intern_prepare p (exec p fuel) findName pushName pb sb s r final Run) as [A [B Tail]].
  clear Run. rename Tail into Run.
  set (start:=setLoc s 2 (fnvPair (locals s 0) (locals s 1))) in *.
  unfold pairLevelInternTail in Run. cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema CIMax) p fuel findName (W 0) start
    persistent signal mid eq_refl A B Find Persistent Layout0 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split;[reflexivity|]. exact (fits _ _ PB (hit _ _ _ _ _ _ _ _ Persistent Layout0 Probe)).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC packedOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply packed_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (packedScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (scratch_low p fuel findName pushName sb ready persistent scratch signal after
        SB eq_refl A B Store Find Push Branch) as [value [Signal Frame]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Frame).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe 13 (heap ready) (W 0) (fnvPair (locals ready 0) (locals ready 1))
        (packKey (locals ready 0) (locals ready 1))=
        [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
      destruct (pair_level_push_call_persistent LevelKind (constructorSchema CIMax) 57 arenaTagTable p fuel pushName ready
        persistent scratch d signal after (pairHasParam arenaTagTable (heap ready) (locals ready 0) (locals ready 1))
        (constructor_schema_wf CIMax) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        A B Store MissProbe eq_refl Push Allocated) as [Signal [Count _]].
      subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 5)); split;[reflexivity|]. rewrite Count. exact (fits _ _ PB (count_bound _ _ _ Persistent)).
Qed.
Definition Store m := exists on p q,
  PackedColumnStore word LevelKind (constructorSchema CIMax) 57 (W 0) (fun z=>z) fnvPair m on p q.
Theorem low k s x y vs t :
  Store (heap s) ->
  invoke P (exec P k) "intern_imax" [x;y] s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intros (on & p & q & Before) Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ D.intern_code Run) as (r & last & Body & Returns & _).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  destruct (body_low P k "imax_find" "imax_push" (W 201326592) (W 2348810240)
    (State (heap s) (localsInit [x;y])) on p q r last
    ltac:(change (201326592 <= 2415919104);lia) ltac:(change (2348810240 <= 2415919104);lia)
    Before D.find_code D.push_code Body) as (v & Eq & Fit).
  subst r vs. exact Fit.
Qed.
End AguaLPendingTempIMaxBounds.
Print Assumptions AguaLPendingTempIMaxBounds.low.
