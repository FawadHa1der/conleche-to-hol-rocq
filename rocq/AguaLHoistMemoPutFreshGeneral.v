(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Actual fresh-put preparation and growth dispatch establish a logically
    valid intermediate table before the common key/count store prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindFunction
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutPrepare AguaLArenaMemoPutNoGrow
  AguaLArenaMemoPutRecord AguaLHoistMemoPutReady AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel AguaLHoistMemoRelation.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindFunction
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutPrepare AguaLArenaMemoPutNoGrow
  AguaLArenaMemoPutRecord AguaLHoistMemoPutReady AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel AguaLHoistMemoRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoPutFreshGeneral.
Lemma hoist_memo_put_general_base schema s : locals (memoPutStart schema s) 7=memoBase schema (heap s).
Proof. unfold memoPutStart;rewrite memo_put_region_base;reflexivity. Qed.
Local Opaque U W add mul memoPutStart.
Theorem hoist_memo_put_fresh_general p fuel schema s r final sparse steps : memoArray schema<>1%nat ->
  HoistSparseRelation schema (heap s) sparse -> locals s 1=W 0 ->
  memoFindModel schema (heap s) (locals s 0) (W 0)=[W 0;locals s 4;steps] ->
  step p (exec p fuel) (memoPutFresh schema (memoGrowBlock schema)) s=Ok(r,final) ->
  r=Normal /\ exists before slot distance count,
    HoistSparseRelation schema before sparse /\
    memoFindModel schema before (locals s 0) (W 0)=[W 0;slot;distance] /\
    heap final=memoFreshPrefix schema before slot (memoStamp schema before) (locals s 0) (W 0) count /\
    locals final 2=locals s 2 /\ locals final 4=slot /\
    (before=heap s \/ exists moved,memoGrowAt schema (memoStamp schema (heap s))
      (memoBase schema (heap s)) (memoCount schema (heap s)) (heap s)=Some(before,moved)).
Proof.
  intros Ctl Relation Key2 Miss Run;apply memo_put_prepared in Run.
  assert (StartRelation:HoistSparseRelation schema (heap (memoPutStart schema s)) sparse) by
    (rewrite memo_put_start_heap;exact Relation).
  assert (StartKey2:locals (memoPutStart schema s) 1=W 0) by (rewrite memo_put_start_other by discriminate;exact Key2).
  assert (StartEpoch:locals (memoPutStart schema s) 6=memoStamp schema (heap (memoPutStart schema s))) by
    (rewrite memo_put_start_stamp,memo_put_start_heap;reflexivity).
  assert (StartBase:locals (memoPutStart schema s) 7=memoBase schema (heap (memoPutStart schema s))) by
    (rewrite hoist_memo_put_general_base,memo_put_start_heap;reflexivity).
  assert (StartCount:locals (memoPutStart schema s) 8=memoCount schema (heap (memoPutStart schema s))) by
    (rewrite memo_put_start_count,memo_put_start_heap;reflexivity).
  assert (StartMiss:memoFindModel schema (heap (memoPutStart schema s)) (locals (memoPutStart schema s) 0) (W 0)=
    [W 0;locals (memoPutStart schema s) 4;steps]).
  { rewrite memo_put_start_heap;repeat rewrite memo_put_start_other by discriminate;exact Miss. }
  destruct (hoist_memo_put_ready p fuel schema (memoPutStart schema s) r final sparse steps Ctl StartRelation
    StartKey2 StartEpoch StartBase StartCount StartMiss Run) as [ready [distance [Record [Inputs [Ready [Epoch [Probe Transition]]]]]]].
  destruct (memo_put_record p (exec p fuel) schema ready r final Record) as [Signal [Memory [Value Slot]]].
  assert (Fields:forall x,(x<3)%nat -> locals ready x=locals s x).
  { intros x Small;rewrite Inputs by exact Small;apply memo_put_start_other;lia. }
  split;[exact Signal|exists (heap ready),(locals ready 4),distance,(add (locals ready 5) (W 1));split;[exact Ready|split]].
  - rewrite memo_put_start_other in Probe by discriminate;exact Probe.
  - split.
    + rewrite Memory,Epoch,(Fields 0%nat),(Fields 1%nat),Key2 by lia;reflexivity.
    + split;[rewrite Value;apply Fields;lia|split;[exact Slot|rewrite memo_put_start_heap in Transition;exact Transition]].
Qed.
Print Assumptions hoist_memo_put_fresh_general.
End AguaLHoistMemoPutFreshGeneral.
