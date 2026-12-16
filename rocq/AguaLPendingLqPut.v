(** Replay the real growth test, header installation, common record
    stores and value store. A growing put takes its destination from
    the second hash probe over the newly installed region. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL
  AguaLArenaMemoLayout AguaLArenaMemoGeometry AguaLArenaMemoFindFunction
  AguaLArenaMemoRehashModel AguaLArenaMemoFreshMemory
  AguaLArenaMemoGrowModel AguaLArenaMemoGrowCode AguaLArenaMemoGrowBlock
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutPrepare
  AguaLArenaMemoPutNoGrow AguaLArenaMemoPutRecord AguaLArenaMemoPutReady
  AguaLArenaMemoPutFreshGeneral AguaLPendingLevelMemo AguaLPendingLqSlots
  AguaLPendingLqFresh AguaLPendingLqGrow.
Import ListNotations X64Words X64CompilerBin AguaL
  AguaLArenaMemoLayout AguaLArenaMemoGeometry AguaLArenaMemoFindFunction
  AguaLArenaMemoRehashModel AguaLArenaMemoFreshMemory
  AguaLArenaMemoGrowModel AguaLArenaMemoGrowCode AguaLArenaMemoGrowBlock
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutPrepare
  AguaLArenaMemoPutNoGrow AguaLArenaMemoPutRecord AguaLArenaMemoPutReady
  AguaLArenaMemoPutFreshGeneral AguaLPendingLevelMemo AguaLPendingLqSlots
  AguaLPendingLqFresh AguaLPendingLqGrow.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLqPut.

Local Opaque U W add mul evalBin memoGrowBlock memoPutRecord memoPutStart memoPutFresh.

Lemma ready p fuel s r final names levels z steps :
  Valid (heap s) names levels z ->
  locals s 6 = memoStamp schema (heap s) ->
  locals s 7 = memoBase schema (heap s) ->
  locals s 8 = memoCount schema (heap s) ->
  memoFindModel schema (heap s) (locals s 0) (locals s 1) = [W 0;locals s 4;steps] ->
  step p (exec p fuel) (memoPutTail schema (memoGrowBlock schema)) s = Ok (r,final) ->
  exists mid distance,
    step p (exec p fuel) (memoPutRecord schema) mid = Ok (r,final) /\
    (forall i, (i < 3)%nat -> locals mid i = locals s i) /\
    Valid (heap mid) names levels z /\ locals mid 6 = memoStamp schema (heap mid) /\
    memoFindModel schema (heap mid) (locals s 0) (locals s 1) =
      [W 0;locals mid 4;distance].
Proof.
  intros Good Epoch Base Count Miss Run. rewrite memo_put_tail_record in Run.
  cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (evalBin BMul (locals s 8) (W 3)) <?
    U (evalBin BMul (evalBin BAdd (locals s 5) (W 1)) (W 4))) eqn:Grow;
    cbn [bind] in Run.
  - destruct (step p (exec p fuel) (memoGrowBlock schema) s)
      as [[signal mid]|error] eqn:Growth; cbn [bind] in Run; [|discriminate].
    destruct (memo_grow_block p fuel schema s signal mid Growth) as
      (Signal & Inputs & E & _ & _ & Model & Probe).
    rewrite Epoch,Base,Count in Model,Probe.
    destruct (grown _ _ _ _ _ _ Good Model) as (Result & Stamp & NewBase & NewCount).
    subst signal. exists mid,(locals mid 9).
    split; [exact Run|]. split; [exact Inputs|]. split; [exact Result|]. split.
    + rewrite E,Stamp. exact Epoch.
    + change (memoSlotProbe (memoArray schema) (heap mid) (locals s 0) (locals s 1)
        (memoStamp schema (heap mid)) (memoBase schema (heap mid)) (memoCount schema (heap mid)) =
        [W 0;locals mid 4;locals mid 9]).
      rewrite Stamp,NewBase,NewCount. exact Probe.
  - exists s,steps. split; [exact Run|]. split; [intros; reflexivity|].
    exact (conj Good (conj Epoch Miss)).
Qed.

Lemma prefix p fuel s r final names levels z steps :
  Valid (heap s) names levels z ->
  memoFindModel schema (heap s) (locals s 0) (locals s 1) = [W 0;locals s 4;steps] ->
  step p (exec p fuel) (memoPutFresh schema (memoGrowBlock schema)) s = Ok (r,final) ->
  r = Normal /\ exists before slot distance count,
    Valid before names levels z /\
    memoFindModel schema before (locals s 0) (locals s 1) = [W 0;slot;distance] /\
    heap final = memoFreshPrefix schema before slot (memoStamp schema before)
      (locals s 0) (locals s 1) count /\
    locals final 2 = locals s 2 /\ locals final 4 = slot.
Proof.
  intros Good Miss Run. apply memo_put_prepared in Run.
  assert (Initial : Valid (heap (memoPutStart schema s)) names levels z).
  { rewrite memo_put_start_heap. exact Good. }
  assert (Epoch : locals (memoPutStart schema s) 6 = memoStamp schema (heap (memoPutStart schema s))).
  { rewrite memo_put_start_heap. exact (memo_put_start_stamp _ _). }
  assert (Base : locals (memoPutStart schema s) 7 = memoBase schema (heap (memoPutStart schema s))).
  { rewrite memo_put_start_heap. exact (memo_put_general_base _ _). }
  assert (Count : locals (memoPutStart schema s) 8 = memoCount schema (heap (memoPutStart schema s))).
  { rewrite memo_put_start_heap. exact (memo_put_start_count _ _). }
  assert (Probe : memoFindModel schema (heap (memoPutStart schema s))
      (locals (memoPutStart schema s) 0) (locals (memoPutStart schema s) 1) =
      [W 0;locals (memoPutStart schema s) 4;steps]).
  { rewrite memo_put_start_heap. repeat rewrite memo_put_start_other by discriminate. exact Miss. }
  destruct (ready _ _ _ _ _ _ _ _ _ Initial Epoch Base Count Probe Run)
    as (mid & distance & Record & Inputs & Before & Stamp & Free).
  destruct (memo_put_record p (exec p fuel) schema mid r final Record)
    as (Signal & Memory & Value & Slot).
  assert (Fields : forall i, (i < 3)%nat -> locals mid i = locals s i).
  { intros i Small. rewrite Inputs by exact Small. apply memo_put_start_other; lia. }
  split; [exact Signal|].
  exists (heap mid),(locals mid 4),distance,(add (locals mid 5) (W 1)).
  split; [exact Before|]. split.
  - repeat rewrite memo_put_start_other in Free by discriminate. exact Free.
  - split.
    + rewrite Memory,Stamp,(Fields 0%nat),(Fields 1%nat) by lia. reflexivity.
    + split; [rewrite Value; apply Fields; lia|exact Slot].
Qed.

Theorem fresh_body p fuel s r final names levels z steps :
  Valid (heap s) names levels z ->
  New names levels z (locals s 0) (locals s 1) (locals s 2) ->
  locals s 3 = W 0 ->
  memoFindModel schema (heap s) (locals s 0) (locals s 1) = [W 0;locals s 4;steps] ->
  step p (exec p fuel) (memoPutBody schema (memoGrowBlock schema)) s = Ok (r,final) ->
  Valid (heap final) names levels z.
Proof.
  intros Good NewAt Fresh Miss Run.
  unfold memoPutBody in Run. cbn [step evalC evalE evalCmp bind] in Run.
  rewrite Fresh,X64Words.eqb_refl in Run. cbn [bind] in Run.
  destruct (step p (exec p fuel) (memoPutFresh schema (memoGrowBlock schema)) s)
    as [[signal mid]|error] eqn:Prefix; cbn [bind] in Run; [|discriminate].
  destruct (prefix p fuel s signal mid names levels z steps Good Miss Prefix)
    as (Signal & before & slot & distance & count & Before & Probe & Memory & Value & Slot).
  subst signal. cbn [bind evalE evalArgs] in Run. rewrite Value,Slot in Run.
  change (evalBin BAdd (evalBin BMul slot (W 4)) (W 3)) with (memoAddress slot 3) in Run.
  destruct (bound (memoAddress slot 3) (words (heap mid) (tier0 (memoArray schema))))
    eqn:Bound; cbn [bind] in Run; [|discriminate].
  injection Run as Signal State. subst r final. cbn [heap setHeap]. rewrite Memory.
  exact (AguaLPendingLqFresh.fresh before names levels z (locals s 0) (locals s 1)
    (locals s 2) slot distance count Before NewAt Probe).
Qed.
End AguaLPendingLqPut.
Print Assumptions
  AguaLPendingLqPut.ready
  AguaLPendingLqPut.prefix
  AguaLPendingLqPut.fresh_body.
