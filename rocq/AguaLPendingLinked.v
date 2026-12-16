(** An ordered phase A handoff determines a unique, typed pending sequence.
    Each element has its original prepared declaration, the visibility
    at installation, the promotion, and the same decoded group at
    handoff and on every successful phase B traversal. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLErecAllocMeaning AguaLEnvRec
  AguaLEnvInstallValue AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingDriver AguaLPendingPhaseB AguaLPendingLoaded
  AguaLPendingOriginRows AguaLPendingDecodedCalls AguaLPendingPrepared
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingSuffix
  AguaLPendingRowBounds AguaLPendingRowPersistent AguaLPendingBlockKeep
  AguaLPendingIndResidual AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLErecAllocMeaning AguaLEnvRec
  AguaLEnvInstallValue AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingDriver AguaLPendingPhaseB AguaLPendingLoaded
  AguaLPendingDecodedCalls AguaLPendingPrepared AguaLPendingOriginStep
  AguaLPendingOriginFold AguaLPendingSuffix AguaLPendingRowBounds AguaLPendingRowPersistent.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLinked.

Local Opaque AguaCheckerSourceProgram preparedDecls invoke exec W U decVG decPend installedGroup.

Theorem keeps lo hi acc m result final j g index v group :
  PoolSmall final ->
  Keeps lo hi acc m result final j g index v group.
Proof.
  intro Size. apply AguaLPendingIndResidual.keeps; [exact Size|].
  intros k a b c d s values t Small Run Read.
  exact (decVG_ext _ _ _ _ (AguaLPendingBlockKeep.extension k a b c d s values t Small Run) Read).
Qed.

Definition original prepared i v vk :=
  Pending (installedGroup prepared (W (Z.of_nat i)) vk) i (Z.to_nat (U v)).

Lemma preserved prepared j i v g len acc folded m count :
  PoolSmall folded ->
  Matched prepared j i v g len acc folded m count ->
  exists fuel s returned mid vk c x ws,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat i);v] s = Ok (returned,mid) /\
    Deferred fuel (W (Z.of_nat i)) v s returned mid g /\
    Raised prepared i v (heap mid) g vk c x ws /\
    Readback prepared i (heap mid) g vk c x ws /\
    decPend (heap mid) j = Some (original prepared i v vk) /\
    decPend m j = Some (original prepared i v vk) /\
    (forall last, PendingRun m count last -> DecodedCall m j (original prepared i v vk)).
Proof.
  intros Size (fuel & s & returned & mid & vk & c & x & ws & Before & New & Run & Push &
    Decode & Issue & Order & Read & Mid & Continue).
  destruct (Continue (keeps _ _ _ _ _ _ _ _ _ _ _ Size)) as [Final Observed].
  exists fuel,s,returned,mid,vk,c,x,ws.
  split; [exact Run|]. split; [exact Push|]. split; [exact Issue|]. split; [exact Read|].
  unfold item in Mid, Final, Observed. rewrite (proj1 (proj2 Read)) in Mid, Final, Observed.
  exact (conj Mid (conj Final Observed)).
Qed.

Definition Linked input m count queue :=
  exists user levels start raw acc folded,
    let len := List.length (preparedDecls user) in
    Parsed input user /\ SourceRows user levels (heap start) raw /\ Closed (heap start) /\
    Items user levels start raw m count acc folded /\
    PoolSmall folded /\ pendCount m = Z.to_nat (U count) /\
    List.length queue = Z.to_nat (U count) /\ Z.to_nat (U count) <= len /\
    forall j, j < Z.to_nat (U count) ->
      exists i d g v fuel s returned mid vk c x ws,
        j <= i < len /\ i + Z.to_nat (U count) <= len + j /\
        nth_error (preparedDecls user) i = Some d /\ Row levels (heap start) raw i d /\
        Stored m j g (W (Z.of_nat i)) v /\ Later m j i /\
        invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
          "install_decl_step" [W (Z.of_nat i);v] s = Ok (returned,mid) /\
        Deferred fuel (W (Z.of_nat i)) v s returned mid g /\
        Raised (heap start) i v (heap mid) g vk c x ws /\
        Readback (heap start) i (heap mid) g vk c x ws /\
        decPend (heap mid) j = Some (original (heap start) i v vk) /\
        decPend m j = Some (original (heap start) i v vk) /\
        nth j queue defaultPending = original (heap start) i v vk /\
        (forall last, PendingRun m count last ->
          DecodedCall m j (original (heap start) i v vk)).

Lemma linked input m count :
  QueueRows input m count -> Linked input m count (queueOf m (Z.to_nat (U count))).
Proof.
  intros (user & levels & start & raw & k & signal & last & pins & pinned & acc & folded &
    packed & compacted & Rest).
  cbv beta zeta in Rest.
  destruct Rest as (Parse & Rows & ClosedAt & Fuel & Result & EndHeap & Names & Empty &
    Run & Intern & Fold & Order & Pack & End & Pool & Size & Count & Bound & All).
  exists user,levels,start,raw,acc,(heap folded). cbv beta zeta.
  split; [exact Parse|]. split; [exact Rows|]. split; [exact ClosedAt|]. split; [exact All|].
  split; [exact Size|]. split; [exact Count|]. split; [apply queue_length|].
  split; [exact Bound|]. intros j Inside.
  destruct (All j Inside) as (i & d & g & v & Rank & Room & At & RowAt & Index &
    Entry & Strict & Match & Called).
  destruct (preserved _ _ _ _ _ _ _ _ _ _ Size Match)
    as (fuel & s & returned & mid & vk & c & x & ws & Step & Push & Issue & Read & Mid & Final & Check).
  exists i,d,g,v,fuel,s,returned,mid,vk,c,x,ws.
  split; [exact Rank|]. split; [exact Room|]. split; [exact At|]. split; [exact RowAt|].
  split; [exact Entry|]. split; [exact Strict|]. split; [exact Step|]. split; [exact Push|].
  split; [exact Issue|]. split; [exact Read|]. split; [exact Mid|]. split; [exact Final|].
  split; [|exact Check]. rewrite queue_record by exact Inside.
  unfold recordAt. rewrite Final. reflexivity.
Qed.

Theorem handoff input pins m count :
  AguaLPendingOriginRows.OrderedChecks input m count ->
  Handoff input pins m count ->
  QueueRows input m count /\
  Linked input m count (queueOf m (Z.to_nat (U count))) /\
  PendR m (queueOf m (Z.to_nat (U count))) /\
  (exists! queue, PendR m queue).
Proof.
  intros Ordered Hand.
  pose proof (match_rows _ _ _ _ Hand Ordered) as Match.
  pose proof (linked _ _ _ Match) as Link.
  split; [exact Match|]. split; [exact Link|].
  destruct Link as (user & levels & start & raw & acc & folded & Rest).
  cbv beta zeta in Rest.
  destruct Rest as (_ & _ & _ & _ & _ & Count & Len & _ & All).
  assert (Decoded : PendR m (queueOf m (Z.to_nat (U count)))).
  { constructor.
    - exact (eq_trans Count (eq_sym Len)).
    - intros j Inside. rewrite Len in Inside.
      destruct (All j Inside) as (i & d & g & v & fuel & s & returned & mid & vk & c & x & ws &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Final & Entry & _).
      rewrite Entry. exact Final.
    - rewrite Count, Z2Nat.id by exact (proj1 (U_range count)).
      exact (proj2 (proj2 (proj2 Hand))). }
  split; [exact Decoded|].
  exists (queueOf m (Z.to_nat (U count))). split; [exact Decoded|].
  intros other Other. exact (unique_queue _ _ _ Decoded Other).
Qed.

End AguaLPendingLinked.
Print Assumptions AguaLPendingLinked.keeps.
Print Assumptions AguaLPendingLinked.handoff.
