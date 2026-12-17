(** Name insertions can change a count and the new parent
    field, including when a growth branch runs. The earlier
    persistent parent links are unchanged on either tier. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaNullaryPushCode
  AguaLArenaNullaryPushHead AguaLArenaNullaryPushInsert AguaLArenaNullaryPushMemory
  AguaLArenaStringPushPrefix AguaLArenaNumberPushPrefix AguaLPendingPinPushes
  AguaLPendingPinRecord AguaLPendingPinWrites AguaLPendingWorkerScratchRecord
  AguaLPendingWorkerPushRows AguaLPendingPinFootprint
  AguaLPendingParamStartChain.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaNullaryPushCode
  AguaLArenaNullaryPushHead AguaLArenaNullaryPushInsert AguaLArenaNullaryPushMemory
  AguaLArenaStringPushPrefix AguaLArenaNumberPushPrefix AguaLPendingPinPushes
  AguaLPendingParamStartChain.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartPush.
Local Notation P := AguaCheckerSourceProgram.

Definition tail c := AguaLPendingPinWrites.skipHeads
  (match c with CStr => 12%nat | CNum => 10%nat | _ => 9%nat end) (body (code c)).
Lemma suffix c : In c [CAnon;CStr;CNum] -> AguaLPendingPinRecord.suffix c (tail c) = true.
Proof. intros [<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma width c : U (W 0) < U (recordWidth (constructorSchema c)).
Proof. destruct c;reflexivity. Qed.
Lemma cap : U (W 67108864) = 67108864.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke add set64.
Lemma push c k mid r t m u values j h :
  In c [CAnon;CStr;CNum] -> U u < 2 ->
  heap mid = appendRecord (constructorSchema c) m u values j
    (count (constructorSchema c) m u) h ->
  PushRoom (constructorSchema c) m u ->
  Z.of_nat (List.length values) = U (recordWidth (constructorSchema c)) ->
  step P (exec P k) (tail c) mid = Ok (r,t) ->
  AguaLPendingWorkerPushRows.Changed c m (heap t) values.
Proof.
  intros Name Tier Mem Room Len Rest. destruct (tier_small_cases _ Tier) as [->| ->].
  - exact (AguaLPendingWorkerPushRows.low _ _ _ _
      (AguaLPendingPinRecord.append c k (tail c) mid r t m values j h
        Mem Room Len (suffix c Name) Rest)).
  - exact (AguaLPendingWorkerPushRows.high _ _ _ _
      (AguaLPendingWorkerScratchRecord.append c k (tail c) mid r t m values j h
        Mem Room Len (suffix c Name) Rest)).
Qed.
Lemma anon_prefix k s r t :
  step P (exec P k) (body (code CAnon)) s = Ok (r,t) ->
  exists mid, heap mid = appendRecord (constructorSchema CAnon) (heap s) (locals s 0)
      [W 0] (locals s 1) (count (constructorSchema CAnon) (heap s) (locals s 0)) (W 0) /\
    PushRoom (constructorSchema CAnon) (heap s) (locals s 0) /\
    step P (exec P k) (tail CAnon) mid = Ok (r,t).
Proof.
  intro Run.
  destruct (nullary_push_head P (exec P k) 33%nat 34%nat (W 34)
    (nullaryPushInsert 33 34 (W 34) (tail CAnon)) s r t Run)
    as (c & g & Count & _ & Cap & _ & Writes).
  assert (C : count (constructorSchema CAnon) (heap s) (locals s 0) = c).
  { unfold count,readWord,getD. cbn [constructorSchema countAddress]. rewrite Count. reflexivity. }
  destruct (nullary_push_insert P (exec P k) 33 34 (W 34) (tail CAnon)
    (pushHeadState s c g) r t Writes) as (o & z & Room & Offset & Generation & Rest).
  exists (pushInsertState 33 34 (W 34) (pushHeadState s c g) o z).
  split.
  - rewrite C. exact (nullary_push_memory (constructorSchema CAnon) s c g o z
      (constructor_schema_wf CAnon) eq_refl Offset Generation).
  - split;[|exact Rest]. unfold PushRoom. rewrite C. cbn [constructorSchema recordWidth nodeCapacity
      wideRecords recordArray]. rewrite one_unsigned.
    cbn [pushHeadState heap locals setLoc Nat.eqb] in Room. unfold bound in Room.
    rewrite cap in Cap. apply Z.leb_gt in Cap. apply Z.ltb_lt in Room. lia.
Qed.
Lemma anon k u xs s replies t :
  U u < 2 -> invoke P (exec P k) "nanon_push" (u::xs) s = Ok (replies,t) ->
  AguaLPendingWorkerPushRows.Changed CAnon (heap s) (heap t) [W 0].
Proof.
  intros Tier Run. destruct (@invoke_body _ _ _ _ _ _ _ _ (source CAnon) Run)
    as (r & last & Body & _ & Final). subst t.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  destruct (anon_prefix _ _ _ _ Body) as (mid & Mem & Room & Rest).
  exact (push CAnon k mid r last (heap s) u [W 0] _ _ (or_introl eq_refl)
    Tier Mem Room eq_refl Rest).
Qed.
Lemma str k u xs s replies t :
  U u < 2 -> invoke P (exec P k) "nstr_push" (u::xs) s = Ok (replies,t) ->
  exists values, AguaLPendingWorkerPushRows.Changed CStr (heap s) (heap t) values.
Proof.
  intros Tier Run. destruct (@invoke_body _ _ _ _ _ _ _ _ (source CStr) Run)
    as (r & last & Body & _ & Final). subst t.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  set (a := State (heap s) (localsInit (u::xs))) in Body.
  destruct (string_push_prefix P (exec P k) (tail CStr) a r last Body)
    as (mid & Mem & _ & _ & Room & Rest).
  exists [locals a 1;locals a 2;locals a 3;locals a 4].
  exact (push CStr k mid r last (heap s) u [locals a 1;locals a 2;locals a 3;locals a 4]
    _ _ (or_intror (or_introl eq_refl)) Tier Mem Room eq_refl Rest).
Qed.
Lemma num k u xs s replies t :
  U u < 2 -> invoke P (exec P k) "nnum_push" (u::xs) s = Ok (replies,t) ->
  exists values, AguaLPendingWorkerPushRows.Changed CNum (heap s) (heap t) values.
Proof.
  intros Tier Run. destruct (@invoke_body _ _ _ _ _ _ _ _ (source CNum) Run)
    as (r & last & Body & _ & Final). subst t.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  set (a := State (heap s) (localsInit (u::xs))) in Body.
  destruct (number_push_prefix P (exec P k) (tail CNum) a r last Body)
    as (mid & Mem & _ & _ & Room & Rest).
  exists [locals a 1;locals a 2].
  exact (push CNum k mid r last (heap s) u [locals a 1;locals a 2]
    _ _ (or_intror (or_intror (or_introl eq_refl))) Tier Mem Room eq_refl Rest).
Qed.
Lemma names c k u xs s replies t :
  c <> CParam -> invoke P (exec P k) (procedure c) (u::xs) s = Ok (replies,t) ->
  (exists values, AguaLPendingWorkerPushRows.Changed c (heap s) (heap t) values) ->
  Good (heap s) -> Good (heap t).
Proof.
  intros Different Run [values Push].
  pose proof (AguaLPendingPinPushes.frame c _ _ _ _ _ Run) as Frame.
  pose proof (AguaLPendingPinFootprint.other c CParam _ _ Frame Different) as Same.
  assert (More : forall d, Grows d (heap s) (heap t)).
  { intro d. destruct (AguaLPendingWorkerPushRows.all_rows _ _ _ _ Frame Push d (W 0) eq_refl)
      as [Count Fields]. split;[exact Count|].
    intros i Live. exact (Fields i Live (W 0) (width d)). }
  refine (carry _ _ (conj (More CAnon) (conj (More CStr) (More CNum))) (More CParam) _).
  unfold N. now rewrite (read_frame_count _ _ _ Same (W 0) eq_refl).
Qed.
End AguaLPendingParamStartPush.
