(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Both actual branches of the put growth guard establish a valid sparse
    table and a free slot before the common fresh-record writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoFindFunction
  AguaLArenaMemoPutPrepare AguaLArenaMemoPutRecord AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel
  AguaLArenaMemoGrowBlock AguaLHoistMemoRelation AguaLHoistMemoGrowthExecution.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoFindFunction
  AguaLArenaMemoPutPrepare AguaLArenaMemoPutRecord AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel
  AguaLArenaMemoGrowBlock AguaLHoistMemoRelation AguaLHoistMemoGrowthExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoPutReady.
Lemma hoist_memo_put_tail_record schema grow : memoPutTail schema grow=
  Seq (Ite (Compare Ult (Binary BMul (Var 8) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 5) (Const (W 1))) (Const (W 4)))) grow Skip) (memoPutRecord schema).
Proof. reflexivity. Qed.
Local Opaque U W add mul evalBin memoGrowBlock memoPutRecord.
Theorem hoist_memo_put_ready p fuel schema s r final sparse steps : memoArray schema<>1%nat ->
  HoistSparseRelation schema (heap s) sparse -> locals s 1=W 0 -> locals s 6=memoStamp schema (heap s) ->
  locals s 7=memoBase schema (heap s) -> locals s 8=memoCount schema (heap s) ->
  memoFindModel schema (heap s) (locals s 0) (W 0)=[W 0;locals s 4;steps] ->
  step p (exec p fuel) (memoPutTail schema (memoGrowBlock schema)) s=Ok(r,final) ->
  exists ready distance,step p (exec p fuel) (memoPutRecord schema) ready=Ok(r,final) /\
    (forall x,(x<3)%nat -> locals ready x=locals s x) /\
    HoistSparseRelation schema (heap ready) sparse /\ locals ready 6=memoStamp schema (heap ready) /\
    memoFindModel schema (heap ready) (locals s 0) (W 0)=[W 0;locals ready 4;distance] /\
    (heap ready=heap s \/ exists moved,memoGrowAt schema (memoStamp schema (heap s))
      (memoBase schema (heap s)) (memoCount schema (heap s)) (heap s)=Some(heap ready,moved)).
Proof.
  intros Ctl Relation Key2 Epoch Base Count Miss Run;rewrite hoist_memo_put_tail_record in Run.
  cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (evalBin BMul (locals s 8) (W 3)) <?
    U (evalBin BMul (evalBin BAdd (locals s 5) (W 1)) (W 4))) eqn:Grow;cbn [bind] in Run.
  - destruct (step p (exec p fuel) (memoGrowBlock schema) s) as [[signal mid]|error] eqn:Growth;cbn [bind] in Run;[|discriminate].
    destruct (hoist_memo_growth_execution p fuel schema s signal mid sparse Ctl Relation Epoch Base Count Growth)
      as [Signal [Inputs [Result [Stamp Probe]]]].
    pose proof (memo_grow_block p fuel schema s signal mid Growth) as [_ [_ [_ [_ [_ [Model _]]]]]].
    subst signal;rewrite Key2 in Probe;rewrite Epoch,Base,Count in Model.
    exists mid,(locals mid 9);split;[exact Run|split;[exact Inputs|split;[exact Result|split;[exact Stamp|split]]]].
    + exact Probe.
    + right;exists (locals mid 5);exact Model.
  - exists s,steps;split;[exact Run|split;[intros;reflexivity|split;[exact Relation|split;[exact Epoch|split;[exact Miss|left;reflexivity]]]]].
Qed.
Print Assumptions hoist_memo_put_ready.
End AguaLHoistMemoPutReady.
