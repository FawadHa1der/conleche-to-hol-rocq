(** Connect each queued triple to the same prepared row and the actual
    promotion that followed its dispatch. The fold is the one obtained
    from the residual execution in OrderedChecks. The prepared scratch flag
    and the source views force the direct promotion path. Only survival
    across the observed installation suffix remains to be proved. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLAbiLayout
  AguaLFrontAllFileFast AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  AguaLErecAllocMeaning AguaLEnvPromoteVg AguaLInstallRowReads AguaLInstallDataFrame
  AguaLPendingRowBounds AguaLPendingRowPersistent AguaLArenaMemory
  AguaLInstallSourceRows AguaLInstallFoldOrdered AguaCheckerSourceProgram
  AguaCheckerEntryAfterFrontend AguaLRomNamesPins AguaCheckerReservedNameValues
  AguaLPendingDecode AguaLPendingReads AguaLPendingMarker AguaLPendingPhaseB
  AguaLPendingDriver AguaLPendingSomeFrame AguaLPendingOriginStep AguaLPendingOriginFold
  AguaLPendingOriginDriver AguaLPendingOriginRows AguaLPendingDecodedCalls
  AguaLPendingInstalled AguaLPendingInstalledFold AguaLPendingCompact AguaLPendingSuffix.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLAbiLayout
  AguaLFrontAllFileFast AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  AguaLErecAllocMeaning AguaLEnvPromoteVg AguaLInstallRowReads AguaLInstallSourceRows
  AguaLPendingRowBounds AguaLPendingRowPersistent
  AguaLInstallFoldOrdered AguaLRomNamesPins AguaLPendingDecode AguaLPendingReads
  AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver AguaLPendingSomeFrame
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingOriginDriver
  AguaLPendingOriginRows AguaLPendingDecodedCalls AguaLPendingInstalled
  AguaLPendingInstalledFold AguaLPendingCompact AguaLPendingSuffix.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingPrepared.

Local Opaque AguaCheckerSourceProgram preparedDecls invoke exec U W abiFuelM
  checkerAfterPreparation marker.

Definition Matched prepared j i v g len acc folded m count :=
  exists fuel s returned mid vk c x ws,
    pendCount (heap s) = j /\ pendCount (heap mid) = Datatypes.S j /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat i);v] s = Ok (returned,mid) /\
    Deferred fuel (W (Z.of_nat i)) v s returned mid g /\
    Decoded prepared (W (Z.of_nat i)) v (heap mid) g /\
    Raised prepared i v (heap mid) g vk c x ws /\
    steps (Datatypes.S i) len (hd (W 0) returned) (heap mid) acc folded /\
    Readback prepared i (heap mid) g vk c x ws /\
    decPend (heap mid) j = Some (item prepared i v vk c x ws) /\
    (Keeps (Datatypes.S i) len (hd (W 0) returned) (heap mid) acc folded
        j g (W (Z.of_nat i)) v (installed prepared i vk c x ws) ->
      decPend m j = Some (item prepared i v vk c x ws) /\
      forall last, PendingRun m count last -> DecodedCall m j (item prepared i v vk c x ws)).

Lemma match_push user levels raw prepared j i v g len acc folded m count :
  Closed prepared -> SourceRows user levels prepared raw ->
  i < List.length (preparedDecls user) ->
  AtPush prepared folded j i v g len acc ->
  Stored m j g (W (Z.of_nat i)) v -> j < Z.to_nat (U count) ->
  (Z.of_nat i < wordModulus)%Z -> erecP m = erecP folded ->
  Matched prepared j i v g len acc folded m count.
Proof.
  intros Flag Rows Range (fuel & s & returned & mid & Before & New & Call & Push & Decode & StoredAt & Tail)
    Entry Inside Bound Pool.
  destruct (raised _ _ _ _ _ Decode) as (vk & c & x & ws & Issued).
  destruct (AguaLPendingRowBounds.source _ _ _ _ _ _ _ _ _ _ _ _ Flag Rows Range Issued)
    as (d & _ & _ & Read).
  exists fuel,s,returned,mid,vk,c,x,ws.
  split; [exact Before|]. split; [exact New|]. split; [exact Call|]. split; [exact Push|].
  split; [exact Decode|]. split; [exact Issued|]. split; [exact Tail|].
  split; [exact Read|].
  destruct Read as (Fit & Same & Meaning). rewrite <- Same in Meaning.
  split; [exact (handoff_record _ _ _ _ _ _ StoredAt Bound Meaning)|].
  intro Frame.
  assert (Out : decPend m j = Some (item prepared i v vk c x ws)).
  { apply (handoff_record _ _ _ _ _ _ Entry Bound). rewrite Pool.
    exact (suffix _ _ _ _ _ _ _ _ _ _ _ Tail Frame ltac:(lia) StoredAt Meaning). }
  split; [exact Out|]. intros last Run. apply observed_call; [exact Out|].
  destruct (pending_reads _ _ _ Run) as [_ [_ Calls]]. exact (Calls j Inside).
Qed.

Definition Items user levels start raw m count acc folded :=
  let len := List.length (preparedDecls user) in
  forall j, j < Z.to_nat (U count) ->
    exists i d g v,
      j <= i < len /\ i + Z.to_nat (U count) <= len + j /\
      nth_error (preparedDecls user) i = Some d /\ Row levels (heap start) raw i d /\
      AtIndex (heap start) i len acc folded /\
      Stored m j g (W (Z.of_nat i)) v /\ Later m j i /\
      Matched (heap start) j i v g len acc folded m count /\
      (forall last, PendingRun m count last -> Called m g v).

Definition QueueRows input m count :=
  exists user levels start raw k signal last pins pinned acc folded packed compacted,
    let len := List.length (preparedDecls user) in
    Parsed input user /\ SourceRows user levels (heap start) raw /\
    Closed (heap start) /\
    abiFuelM = Datatypes.S k /\ [marker count] = retVal signal /\ m = heap last /\
    NamesPinned (heap start) (W 1) checkerReservedPrimaryNames /\
    pendCount (heap start) = 0 /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      checkerAfterPreparation (setLocs start [2%nat] [W 0]) = Ok (signal,last) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "intern_all_pins" [] (setLocs start [2%nat] [W 0]) = Ok (pins,pinned) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_fold_go" [W 0;W (Z.of_nat len);W 0]
      (setLoc (setLocs pinned [2%nat] pins) 3 (W (Z.of_nat len))) = Ok ([acc],folded) /\
    steps 0 len (W 0) (heap pinned) acc (heap folded) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "par_compact" [acc;locals folded 0] (setLocs folded [4%nat] [acc]) = Ok (packed,compacted) /\
    m = heap compacted /\ erecP m = erecP (heap folded) /\ PoolSmall (heap folded) /\
    pendCount m = Z.to_nat (U count) /\ Z.to_nat (U count) <= len /\
    Items user levels start raw m count acc (heap folded).

Theorem match_rows input pins m count :
  Handoff input pins m count -> OrderedChecks input m count -> QueueRows input m count.
Proof.
  intros Hand (user & levels & start & raw & k & signal & last & Parse & Rows & Flag & Fuel &
    Result & EndHeap & Reserved & Zero & Run & Calls & Count & Size & AddressesAt).
  destruct Calls as (pv & pinned & acc & folded & packed & compacted & Intern & _ & _ &
    Fold & Order & Each & _ & Pack & Last).
  assert (End : m = heap compacted) by (rewrite EndHeap, Last; reflexivity).
  assert (Small : PoolSmall (heap folded)).
  { pose proof (handoff_size _ _ _ _ Hand) as Capacity.
    rewrite End in Capacity. exact (prior _ _ _ _ _ _ Pack Capacity). }
  assert (Pool : erecP m = erecP (heap folded)).
  { rewrite End. exact (compact_pool _ _ _ _ _ Pack). }
  pose proof (AguaLInstallDataFrame.preserved _ "intern_all_pins" _ _ _ _ eq_refl Intern) as Frame.
  assert (Bound : (Z.of_nat (List.length (preparedDecls user)) < wordModulus)%Z).
  { rewrite <- (proj1 Rows). exact (proj2 (U_range _)). }
  exists user,levels,start,raw,k,signal,last,pv,pinned,acc,folded,packed,compacted.
  split; [exact Parse|]. split; [exact Rows|]. split; [exact Flag|]. split; [exact Fuel|].
  split; [exact Result|]. split; [exact EndHeap|]. split; [exact Reserved|].
  split; [exact Zero|]. split; [exact Run|]. split; [exact Intern|]. split; [exact Fold|].
  split; [exact Order|]. split; [exact Pack|]. split; [exact End|]. split; [exact Pool|].
  split; [exact Small|]. split; [exact Count|]. split; [exact Size|]. intros j Inside.
  destruct (AddressesAt j Inside) as (i & d & g & v & Rank & Room & At & RowAt &
     Index & [Entry _] & Strict & CalledAt).
  exists i,d,g,v. split; [exact Rank|]. split; [exact Room|]. split; [exact At|].
  split; [exact RowAt|]. split; [exact (proj2 (proj1 (Each i d) At))|].
  split; [exact Entry|]. split; [exact Strict|]. split; [|exact CalledAt].
  refine (match_push user levels raw (heap start) j i v g (List.length (preparedDecls user))
    acc (heap folded) m count Flag Rows (proj2 Rank) _ Entry Inside ltac:(lia) Pool).
  destruct (unchanged_call "intern_all_pins" _ _ _ _ _ eq_refl Intern) as [First _].
  destruct (unchanged_call "par_compact" _ _ _ _ _ eq_refl Pack) as [Final Array].
  cbn [heap setLocs setLoc] in First, Final, Array.
  rewrite <- Count, End, Final in Inside. rewrite End in Entry.
  unfold Stored in Entry. rewrite Array in Entry.
  destruct (pushed _ _ _ _ _ _ _ Order Frame Small Bound j ltac:(lia))
    as (q & h & w & Range & Observed & Actual).
  destruct (unique_slot (heap folded) j g (W (Z.of_nat i)) v _ _ _ Entry Observed)
    as (G & Codes & V).
  apply (f_equal U) in Codes. rewrite Index, word_constant_value in Codes by lia.
  assert (Equal : i = q) by lia. subst q h w. exact Actual.
Qed.

End AguaLPendingPrepared.
Print Assumptions AguaLPendingPrepared.match_rows.
