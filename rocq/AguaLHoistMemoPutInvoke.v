(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** The real five-argument memo call inserts a fresh logical ID with or
    without growth, restores caller locals, and exposes its physical writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindFunction AguaLArenaMemoFreshMemory AguaLArenaMemoPutCode AguaLArenaMemoGrowCode
  AguaLArenaMemoGrowModel AguaLHoistMemoRelation AguaLFrontTableOverwrite AguaLHoistMemoPutGeneral.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindFunction AguaLArenaMemoFreshMemory AguaLArenaMemoPutCode AguaLArenaMemoGrowCode
  AguaLArenaMemoGrowModel AguaLHoistMemoRelation AguaLFrontTableOverwrite AguaLHoistMemoPutGeneral.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoPutInvoke.
Theorem hoist_memo_put_fresh_invoke p fuel name schema s key value slot steps values final sparse :
  lookup p name=Some (exactMemoPut schema (memoGrowBlock schema)) -> memoArray schema<>1%nat ->
  HoistSparseRelation schema (heap s) sparse -> key<>tombstone -> U value<wordModulus ->
  memoFindModel schema (heap s) key (W 0)=[W 0;slot;steps] ->
  invoke p (exec p fuel) name [key;W 0;value;W 0;slot] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\ HoistSparseRelation schema (heap final) (bindFront sparse key value) /\
  exists before newslot count,heap final=memoFreshMemory schema before newslot (memoStamp schema before) key (W 0) value count /\
    (before=heap s \/ exists moved,memoGrowAt schema (memoStamp schema (heap s))
      (memoBase schema (heap s)) (memoCount schema (heap s)) (heap s)=Some(before,moved)).
Proof.
  intros Lookup Ctl Relation Allowed Fits Miss Run;apply invoke_body with (fd:=exactMemoPut schema (memoGrowBlock schema)) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (memoPutBody schema (memoGrowBlock schema))
    (State (heap s) (localsInit [key;W 0;value;W 0;slot]))=Ok(r,last)) in Body.
  destruct (hoist_memo_put_fresh_body p fuel schema (State (heap s) (localsInit [key;W 0;value;W 0;slot]))
    r last sparse steps Ctl Relation eq_refl eq_refl Allowed Fits Miss Body) as [Signal [Result Memory]].
  subst r final;exact (conj Values (conj eq_refl (conj Result Memory))).
Qed.
Print Assumptions hoist_memo_put_fresh_invoke.
End AguaLHoistMemoPutInvoke.
