(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** The actual growth block preserves the complete sparse table and returns
    a free-slot probe in the newly installed physical region. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowBlock AguaLHoistMemoRelation AguaLHoistMemoGrowth.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashModel
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowBlock AguaLHoistMemoRelation AguaLHoistMemoGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoGrowthExecution.
Theorem hoist_memo_growth_execution p fuel schema s signal final table : memoArray schema<>1%nat ->
  HoistSparseRelation schema (heap s) table -> locals s 6=memoStamp schema (heap s) ->
  locals s 7=memoBase schema (heap s) -> locals s 8=memoCount schema (heap s) ->
  step p (exec p fuel) (memoGrowBlock schema) s=Ok(signal,final) ->
  signal=Normal /\ (forall x,(x<3)%nat -> locals final x=locals s x) /\
  HoistSparseRelation schema (heap final) table /\ locals final 6=memoStamp schema (heap final) /\
  memoSlotProbe (memoArray schema) (heap final) (locals s 0) (locals s 1)
    (memoStamp schema (heap final)) (memoBase schema (heap final)) (memoCount schema (heap final))=
    [W 0;locals final 4;locals final 9].
Proof.
  intros Ctl Relation Epoch Base Count Run.
  destruct (memo_grow_block p fuel schema s signal final Run) as [Signal [Inputs [E [B [C [Model Probe]]]]]].
  rewrite Epoch,Base,Count in Model,Probe.
  destruct (hoist_memo_growth schema (heap s) table (heap final) (locals final 5) Ctl Relation Model)
    as [Result [Stamp [NewBase NewCount]]].
  split;[exact Signal|split;[exact Inputs|split;[exact Result|split]]].
  - rewrite E,Stamp;exact Epoch.
  - rewrite Stamp,NewBase,NewCount;exact Probe.
Qed.
Print Assumptions hoist_memo_growth_execution.
End AguaLHoistMemoGrowthExecution.
