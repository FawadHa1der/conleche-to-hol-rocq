(** Actual ls_push can only leave an existing high descriptor in
    place or append its own (offset,length) on a scratch miss. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLProtectedArray
  AguaLProtectedControlCell AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFields
  AguaLArenaAppendReads AguaLArenaAppendRecordRoom AguaLArenaAppendOtherCount
  AguaLArenaUniverseListPushPrefix AguaLArenaUniverseListPushCode
  AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadLoop AguaLArenaHandleTagTable
  AguaLPendingSlicePush AguaLPendingSliceIntern AguaLPendingSliceRows AguaLPendingTempListPiScratch AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLProtectedArray
  AguaLProtectedControlCell AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFields
  AguaLArenaAppendReads AguaLArenaAppendRecordRoom AguaLArenaAppendOtherCount
  AguaLArenaUniverseListPushPrefix AguaLArenaUniverseListPushCode
  AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadLoop AguaLArenaHandleTagTable
  AguaLPendingTempListPiScratch.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiAppend.
Local Notation P := AguaCheckerSourceProgram.
Local Notation L := (constructorSchema CLevels).
Module R := AguaLPendingSliceRows.
Module S := AguaLPendingSlicePush.
Definition plain c :=
  arraySafeb 39 (fun _ => false) c && controlSafeb (W 41) (fun _ => false) c.
Lemma tail : plain S.tailU = true.
Proof. vm_compute. reflexivity. Qed.
Lemma index : add (countAddress L) (W 1) = W 41.
Proof. reflexivity. Qed.
Lemma diff : tierA (recordArray L) (W 1) <> tierA (recordArray L) (W 0).
Proof. discriminate. Qed.
Lemma width : U (W 0) < U (recordWidth L) /\ U (W 1) < U (recordWidth L).
Proof. split;reflexivity. Qed.
Lemma fits : U (W 1) < 2 /\ U (W 0) < 2.
Proof. split;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Lemma frame m t i o n :
  words t (tierA (recordArray L) (W 1)) = words m (tierA (recordArray L) (W 1)) ->
  readWord t (tier0 1) (W 41) = readWord m (tier0 1) (W 41) ->
  Pick t i o n -> Pick m i o n.
Proof.
  intros Array Control (Live & Start & Size). unfold count in Live.
  unfold Pick,count. rewrite index in Live |- *. rewrite Control in Live.
  unfold field,readWord in Start,Size. rewrite Array in Start,Size.
  exact (conj Live (conj Start Size)).
Qed.
Lemma same k c s r t i o n :
  plain c = true -> step P (exec P k) c s = Ok (r,t) ->
  Pick (heap t) i o n -> Pick (heap s) i o n.
Proof.
  unfold plain. intros Safe Run. apply andb_true_iff in Safe as [A B]. intro Row. refine (frame _ _ _ _ _ _ _ Row).
  - exact (exec_array_preserved 39 (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Impossible;discriminate) c s r t A Run
      (tierA (recordArray L) (W 1)) eq_refl).
  - exact (exec_control_preserved (W 41) (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Impossible;discriminate) c s r t B Run).
Qed.
Definition Result m u o n i x y :=
  Pick m i x y \/ (u = W 1 /\ i = count L m (W 1) /\ x = o /\ y = n).
Lemma append m u o n h j :
  (u = W 0 \/ u = W 1) -> PushRoom L m u ->
  forall i x y, Pick (appendRecord L m u [o;n;h] j (count L m u) h) i x y ->
  Result m u o n i x y.
Proof.
  intros [-> | ->] Room i x y (Live & Start & Size).
  - left. rewrite (append_count_other L _ _ _ _ _ _ _ (constructor_schema_wf CLevels)
      (proj2 fits) (proj1 fits) ltac:(intro E;exact (AguaLPendingSliceIntern.one_ne_zero (eq_sym E)))) in Live.
    unfold field,readWord in Start,Size.
    rewrite (append_array_frame L _ _ _ _ _ _ _ diff ltac:(discriminate) ltac:(discriminate))
      in Start,Size. exact (conj Live (conj Start Size)).
  - assert (Cap : U (count L m (W 1)) < 67108864) by exact (proj1 Room).
    assert (Upper : U i <= U (count L m (W 1))).
    { unfold count in Live |- *.
      exact (R.upper_from_control i _ _ _ Cap Live (append_control L m (W 1) [o;n;h] j
        (count L m (W 1)) h (add (countAddress L) (W 1))
        (constructor_schema_wf CLevels) (proj1 fits))). }
    assert (Len : Z.of_nat (List.length [o;n;h]) = U (recordWidth L)).
    { change (3 = U (W 3)). rewrite U_W. reflexivity. }
    destruct (Z.eq_dec (U i) (U (count L m (W 1)))) as [Fresh|Old].
    + apply U_injective in Fresh. subst i.
      rewrite (append_complete_field L _ _ _ _ _ _ (constructor_schema_wf CLevels)
        Room (proj1 width) Len) in Start.
      rewrite (append_complete_field L _ _ _ _ _ _ (constructor_schema_wf CLevels)
        Room (proj2 width) Len) in Size.
      right. split;[reflexivity|]. split;[reflexivity|].
      rewrite <- Start,<- Size. split;reflexivity.
    + destruct (R.older _ _ Cap Upper Old) as (CapC & CapI & Smaller & Apart).
      assert (At : forall col, U col < U (recordWidth L) ->
        field L (appendRecord L m (W 1) [o;n;h] j (count L m (W 1)) h)
          (W 1) i col = field L m (W 1) i col).
      { intros col Small. apply append_field_old.
        - exact (constructor_schema_wf CLevels).
        - exact (proj1 fits).
        - exact (proj1 fits).
        - exact CapC.
        - exact CapI.
        - exact Small.
        - rewrite Len. apply Z.le_refl.
        - right;exact Apart. }
      rewrite (At _ (proj1 width)) in Start. rewrite (At _ (proj2 width)) in Size.
      left. exact (conj Smaller (conj Start Size)).
Qed.
Theorem push k u o n h j s vs t :
  (u = W 0 \/ u = W 1) ->
  invoke P (exec P k) "ls_push" [u;o;n;h;j] s = Ok (vs,t) ->
  forall i x y, Pick (heap t) i x y -> Result (heap s) u o n i x y.
Proof.
  intros Tier Run i x y Row.
  destruct (@invoke_body _ _ _ _ _ _ _ _ S.codeU Run) as [r [last [Body [_ End]]]].
  subst t. destruct k as [|k]; [discriminate|].
  change (step P (exec P k)
    (Seq (universeListReadPrefix arenaTagTable)
      (universeListPushHead (universeListPushInsert S.tailU)))
    (State (heap s) (localsInit [u;o;n;h;j])) = Ok (r,last)) in Body.
  destruct (universe_list_read_then P arenaTagTable k _ _ _ _ Body)
    as (a & Heap & _ & Frame & Rest).
  destruct (universe_list_push_prefix _ _ _ _ _ _ Rest)
    as (mid & Equal & _ & _ & _ & Room & Tail).
  pose proof (same _ _ _ _ _ _ _ _ tail Tail Row) as Old.
  rewrite Heap,(Frame 0%nat ltac:(lia)) in Equal,Room.
  rewrite (Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)),(Frame 3%nat ltac:(lia)),
    (Frame 4%nat ltac:(lia)) in Equal.
  rewrite Equal in Old. exact (append _ _ _ _ _ _ Tier Room _ _ _ Old).
Qed.
End AguaLPendingTempListPiAppend.
Print Assumptions AguaLPendingTempListPiAppend.same AguaLPendingTempListPiAppend.push.
