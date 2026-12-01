(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Complete actual fresh sparse put, including real growth when selected.
    The final value store establishes the extended logical ID table. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLArenaMemoFindFunction AguaLArenaMemoFreshMemory AguaLArenaMemoPutCode
  AguaLHoistMemoPutFreshGeneral AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel
  AguaLHoistMemoRelation AguaLFrontTableOverwrite AguaLHoistSparseInsert.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoGeometry AguaLArenaMemoFindFunction AguaLArenaMemoFreshMemory AguaLArenaMemoPutCode
  AguaLHoistMemoPutFreshGeneral AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel
  AguaLHoistMemoRelation AguaLFrontTableOverwrite AguaLHoistSparseInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoPutGeneral.
Local Opaque U W evalBin add mul memoPutFresh.
Theorem hoist_memo_put_fresh_body p fuel schema s r final sparse steps : memoArray schema<>1%nat ->
  HoistSparseRelation schema (heap s) sparse -> locals s 3=W 0 -> locals s 1=W 0 ->
  locals s 0<>tombstone -> U (locals s 2)<wordModulus ->
  memoFindModel schema (heap s) (locals s 0) (W 0)=[W 0;locals s 4;steps] ->
  step p (exec p fuel) (memoPutBody schema (memoGrowBlock schema)) s=Ok(r,final) ->
  r=Returned [W 0] /\ HoistSparseRelation schema (heap final) (bindFront sparse (locals s 0) (locals s 2)) /\
  exists before slot count,heap final=memoFreshMemory schema before slot (memoStamp schema before)
    (locals s 0) (W 0) (locals s 2) count /\
    (before=heap s \/ exists moved,memoGrowAt schema (memoStamp schema (heap s))
      (memoBase schema (heap s)) (memoCount schema (heap s)) (heap s)=Some(before,moved)).
Proof.
  intros Ctl Relation Fresh Key2 Allowed Fits Miss Run;unfold memoPutBody in Run;cbn [step evalC evalE evalCmp bind] in Run.
  rewrite Fresh,X64Words.eqb_refl in Run;cbn [bind] in Run.
  destruct (step p (exec p fuel) (memoPutFresh schema (memoGrowBlock schema)) s)
    as [[signal mid]|error] eqn:Prefix;cbn [bind] in Run;[|discriminate].
  destruct (hoist_memo_put_fresh_general p fuel schema s signal mid sparse steps Ctl Relation Key2 Miss Prefix)
    as [Signal [before [slot [distance [count [Before [Probe [Memory [Value [Slot Transition]]]]]]]]]];subst signal.
  cbn [bind evalE evalArgs] in Run;rewrite Value,Slot in Run.
  change (evalBin BAdd (evalBin BMul slot (W 4)) (W 3)) with (memoAddress slot 3) in Run.
  destruct (bound (memoAddress slot 3) (words (heap mid) (tier0 (memoArray schema)))) eqn:Bound;cbn [bind] in Run;[|discriminate].
  injection Run as Signal State;subst r final;split;[reflexivity|].
  assert (Output:heap (setHeap mid (set64 (heap mid) (tier0 (memoArray schema)) (memoAddress slot 3) (locals s 2)))=
    memoFreshMemory schema before slot (memoStamp schema before) (locals s 0) (W 0) (locals s 2) count).
  { cbn [heap setHeap];rewrite Memory;reflexivity. }
  split.
  - rewrite Output;eapply hoist_sparse_insert;try eassumption.
  - exists before,slot,count;split;[exact Output|exact Transition].
Qed.
Print Assumptions hoist_memo_put_fresh_body.
End AguaLHoistMemoPutGeneral.
