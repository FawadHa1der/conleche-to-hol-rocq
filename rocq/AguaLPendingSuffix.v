(** Follow an actual insertion to the handoff and its eventual check.
    The residual frame only concerns the decoded group of an existing
    slot at the exact later calls of this fold. No compaction or phase B
    frame, width hypothesis for the index, or EREC length is assumed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLAbiLayout
  AguaLErecCiWrites AguaLEnvRec AguaLEnvInstallValue AguaLEnvPromoteVg
  AguaLInstallFoldOrdered AguaLInstallDeferred AguaCheckerSourceProgram
  AguaLPendingDecode AguaLPendingReads AguaLPendingPhaseB AguaLPendingDriver
  AguaLPendingPromoted AguaLPendingOriginStep AguaLPendingOriginFold
  AguaLPendingDecodedCalls AguaLPendingInstalled AguaLPendingInstalledFold
  AguaLPendingCompact.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLAbiLayout
  AguaLEnvRec AguaLEnvInstallValue AguaLEnvPromoteVg AguaLInstallFoldOrdered
  AguaLPendingDecode AguaLPendingReads AguaLPendingPhaseB AguaLPendingDriver
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingDecodedCalls
  AguaLPendingInstalled AguaLPendingInstalledFold AguaLPendingCompact.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingSuffix.
Local Opaque AguaCheckerSourceProgram exec invoke W U decVG abiFuelM.

Definition steps := Ordered AguaCheckerSourceProgram "install_decl_step".

(** The prefix and tail restrict the obligation to calls on the observed
    path. [Keeps] is vacuous for a push by the last declaration. *)
Definition Keeps lo hi acc m result final j g index v group :=
  forall n a fuel s values t,
    lo <= n < hi ->
    steps lo n acc m a (heap s) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat n);a] s = Ok (values,t) ->
    steps (Datatypes.S n) hi (hd (W 0) values) (heap t) result final ->
    j < pendCount (heap s) -> Stored (heap s) j g index v ->
    decVG (erecP (heap s)) (Z.to_nat (U g)) = Some group ->
    decVG (erecP (heap t)) (Z.to_nat (U g)) = Some group.

Lemma empty_suffix stop a m result final j g index v group :
  Keeps stop stop a m result final j g index v group.
Proof. intros n x fuel s values t Range. exfalso. lia. Qed.

Lemma suffix lo hi acc m result final j g index v group :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi acc m result final ->
  Keeps lo hi acc m result final j g index v group ->
  j < pendCount m -> Stored m j g index v ->
  decVG (erecP m) (Z.to_nat (U g)) = Some group ->
  decVG (erecP final) (Z.to_nat (U g)) = Some group.
Proof.
  intro Order. induction Order as [n a first|
    n len a first k start returned mid r last Lt Begin Run Tail IH];
    intros Frame Inside Entry Decode.
  - exact Decode.
  - destruct (declaration _ _ _ _ _ _ Run) as [Prefix Change].
    assert (InSlot : j < pendCount (heap start)) by (rewrite Begin; exact Inside).
    assert (Read : Stored (heap start) j g index v) by (rewrite Begin; exact Entry).
    apply IH.
    + intros q b fuel s values t Range Before Call After At StoredAt Group.
      apply (Frame q b fuel s values t); [lia| |exact Call|exact After|exact At|exact StoredAt|exact Group].
      unfold steps in Before |- *. eapply AguaLInstallFoldOrdered.next with
        (fuel:=k) (start:=start) (returned:=returned) (middle:=mid);
        [lia|exact Begin|exact Run|exact Before].
    + destruct Change as [Equal|[More _]]; lia.
    + exact (Prefix _ _ _ _ InSlot Read).
    + apply (Frame n a k start returned mid);
        [lia| |exact Run|exact Tail|exact InSlot|exact Read|].
      * rewrite Begin. constructor.
      * rewrite Begin. exact Decode.
Qed.

Definition installed prepared i vk c x ws :=
  AguaLPendingPromoted.group (installedGroup prepared (W (Z.of_nat i)) vk) c x ws.

Definition Raised prepared i v mid g vk c x ws :=
  exists ci code fuel src next before pointers promoted pushed,
    AguaLInstallDeferred.Tagged
      (AguaLErecCiWrites.declWord prepared (W (Z.of_nat i)) 1) ci code vk /\
    decVG (erecP (heap before)) (Z.to_nat (U src)) =
      Some (installedGroup prepared (W (Z.of_nat i)) vk) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "promote_vg" [src;next] before = Ok (pointers,promoted) /\
    g = hd (W 0) pointers /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "pend_push" [g;W (Z.of_nat i);v] (setLocs promoted [8%nat] pointers) = Ok ([W 0],pushed) /\
    ReturnedWords fuel src (heap before) (installedGroup prepared (W (Z.of_nat i)) vk) c x ws /\
    (Fits c x ws ->
     decVG (erecP mid) (Z.to_nat (U g)) = Some (installed prepared i vk c x ws)).

Lemma raised prepared i v mid g :
  Decoded prepared (W (Z.of_nat i)) v mid g ->
  exists vk c x ws, Raised prepared i v mid g vk c x ws.
Proof.
  intros (budget & s & replies & action & k & rv & reset & tag & raw & ci & code & vk &
    start & next & src & called & _ & _ & _ & _ & _ & Tag & _ & _ & _ & _ & _ & TagAt &
    _ & fuel & before & pointers & promoted & pushed & c & x & ws &
    Input & Pool & Promote & Dst & Push & _ & Words & _ & _ & Decode).
  exists vk,c,x,ws,ci,code,fuel,src,next,before,pointers,promoted,pushed.
  split; [rewrite <- TagAt; exact Tag|]. split; [rewrite Pool; exact Input|].
  split; [exact Promote|]. split; [exact Dst|]. split; [exact Push|].
  split; [exact Words|exact Decode].
Qed.

Definition item prepared i v vk c x ws :=
  Pending (installed prepared i vk c x ws) i (Z.to_nat (U v)).

Lemma handoff_record m j i g v group :
  Stored m j g (W (Z.of_nat i)) v ->
  (Z.of_nat i < wordModulus)%Z ->
  decVG (erecP m) (Z.to_nat (U g)) = Some group ->
  decPend m j = Some (Pending group i (Z.to_nat (U v))).
Proof.
  intros (G & I & V) Bound Decode. apply (proj2 (decPend_spec _ _ _)).
  exists g,(W (Z.of_nat i)),v. split; [exact G|]. split; [exact I|].
  split; [exact V|]. split; [exact Decode|]. split; [|reflexivity].
  rewrite word_constant_value, Nat2Z.id; [reflexivity|lia].
Qed.

Theorem at_handoff input pins m count :
  Handoff input pins m count ->
  exists k s pinValues pinned limit acc folded packed compacted,
    abiFuelM = Datatypes.S k /\ pendCount (heap s) = 0 /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "intern_all_pins" [] s = Ok (pinValues,pinned) /\
    ld64 (heap pinned) (tier0 67) (W 0) = Ok limit /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_fold_go" [W 0;limit;W 0] (setLoc (setLocs pinned [2%nat] pinValues) 3 limit)
      = Ok ([acc],folded) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "par_compact" [acc;locals folded 0] (setLocs folded [4%nat] [acc]) = Ok (packed,compacted) /\
    m = heap compacted /\ erecP m = erecP (heap folded) /\
    let len := Z.to_nat (U limit) in
    forall j, j < Z.to_nat (U count) ->
      exists i g v fuel start returned mid vk c x ws,
        j <= i < len /\ i + pendCount m <= len + j /\
        Stored m j g (W (Z.of_nat i)) v /\ Later m j i /\
        pendCount (heap start) = j /\ pendCount (heap mid) = Datatypes.S j /\
        invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
          "install_decl_step" [W (Z.of_nat i);v] start = Ok (returned,mid) /\
        Deferred fuel (W (Z.of_nat i)) v start returned mid g /\
        Decoded (heap s) (W (Z.of_nat i)) v (heap mid) g /\
        Raised (heap s) i v (heap mid) g vk c x ws /\
        steps (Datatypes.S i) len (hd (W 0) returned) (heap mid) acc (heap folded) /\
        (Fits c x ws ->
         Keeps (Datatypes.S i) len (hd (W 0) returned) (heap mid) acc (heap folded)
           j g (W (Z.of_nat i)) v (installed (heap s) i vk c x ws) ->
         decPend m j = Some (item (heap s) i v vk c x ws) /\
         forall last, PendingRun m count last -> DecodedCall m j (item (heap s) i v vk c x ws)).
Proof.
  intro Hand.
  destruct (history _ _ _ _ Hand) as (k & s & pinValues & pinned & limit & acc &
    folded & packed & compacted & Fuel & Zero & Pins & Len & Fold & Compact & EndHeap &
    Count & Rest).
  cbv beta zeta in Rest. destruct Rest as [Slots All].
  assert (Pool : erecP m = erecP (heap folded)).
  { rewrite EndHeap. exact (compact_pool _ _ _ _ _ Compact). }
  exists k,s,pinValues,pinned,limit,acc,folded,packed,compacted.
  split; [exact Fuel|]. split; [exact Zero|]. split; [exact Pins|]. split; [exact Len|].
  split; [exact Fold|]. split; [exact Compact|]. split; [exact EndHeap|]. split; [exact Pool|].
  cbv beta zeta. intros j Inside.
  destruct (All j Inside) as (i & g & v & Rank & Space & Entry & After & At & _).
  destruct At as (fuel & start & returned & mid & Before & New & Call & Push & Decode & StoredAt & Tail).
  destruct (raised _ _ _ _ _ Decode) as (vk & c & x & ws & Issued).
  exists i,g,v,fuel,start,returned,mid,vk,c,x,ws.
  split; [exact Rank|]. split; [exact Space|]. split; [exact Entry|]. split; [exact After|].
  split; [exact Before|]. split; [exact New|]. split; [exact Call|]. split; [exact Push|].
  split; [exact Decode|]. split; [exact Issued|]. split; [exact Tail|].
  intros Fit Frame.
  destruct Issued as (ci & code & k' & src & next & before & pointers & promoted & pushed &
    _ & _ & _ & _ & _ & _ & Fitted).
  assert (Bound : (Z.of_nat i < wordModulus)%Z).
  { pose proof (U_range limit) as Range.
    assert (Exact : Z.of_nat (Z.to_nat (U limit)) = U limit)
      by (apply Z2Nat.id; exact (proj1 Range)).
    lia. }
  assert (Out : decPend m j = Some (item (heap s) i v vk c x ws)).
  { apply (handoff_record _ _ _ _ _ _ Entry Bound). rewrite Pool.
    exact (suffix _ _ _ _ _ _ _ _ _ _ _ Tail Frame ltac:(lia) StoredAt (Fitted Fit)). }
  split; [exact Out|]. intros last Run. apply observed_call; [exact Out|].
  destruct (pending_reads _ _ _ Run) as [_ [_ Reads]]. exact (Reads j Inside).
Qed.

End AguaLPendingSuffix.
Print Assumptions
  AguaLPendingSuffix.suffix
  AguaLPendingSuffix.at_handoff.
