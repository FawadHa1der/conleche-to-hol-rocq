(** Complete source growth refinement: checked doubled-region setup, actual
    rehash, header installation, and incoming free-slot search. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashCode
  AguaLArenaMemoRehashModel AguaLArenaMemoRehashState AguaLArenaMemoRehashLoop
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel AguaLArenaMemoGrowPrepare AguaLArenaMemoGrowFinish.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRehashCode
  AguaLArenaMemoRehashModel AguaLArenaMemoRehashState AguaLArenaMemoRehashLoop
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel AguaLArenaMemoGrowPrepare AguaLArenaMemoGrowFinish.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowBlock.
Local Opaque U W add mul memoRehashLoop memoGrowTail memoGrowStart.
Theorem memo_grow_block p fuel schema s r final : step p (exec p fuel) (memoGrowBlock schema) s=Ok(r,final) ->
  r=Normal /\ (forall x,(x<3)%nat -> locals final x=locals s x) /\
  locals final 6=locals s 6 /\ locals final 7=add (locals s 7) (locals s 8) /\ locals final 8=mul (locals s 8) (W 2) /\
  memoGrowAt schema (locals s 6) (locals s 7) (locals s 8) (heap s)=Some(heap final,locals final 5) /\
  memoSlotProbe (memoArray schema) (heap final) (locals s 0) (locals s 1) (locals s 6)
    (add (locals s 7) (locals s 8)) (mul (locals s 8) (W 2))=[W 0;locals final 4;locals final 9].
Proof.
  intro Run;destruct (memo_grow_prepared p (exec p fuel) schema s r final Run) as [Nonzero [Capacity Prepared]].
  cbn [step] in Prepared.
  destruct (step p (exec p fuel) (memoRehashLoop (memoArray schema)) (memoGrowStart s))
    as [[signal mid]|error] eqn:Loop;cbn [bind] in Prepared;[|discriminate].
  change (exec p (Datatypes.S fuel) (memoRehashLoop (memoArray schema)) (memoGrowStart s)=Ok(signal,mid)) in Loop.
  destruct (memo_rehash_loop p (Datatypes.S fuel) (memoArray schema) (memoGrowStart s) signal mid Loop)
    as [Signal [Fields Model]];subst signal.
  destruct (memo_grow_finish p fuel schema mid r final Prepared) as [Signal [Memory [FinalFields Probe]]].
  assert (Epoch:locals mid 6=locals s 6).
  { rewrite Fields by lia;apply memo_grow_start_other;discriminate. }
  assert (Base:locals mid 7=add (locals s 7) (locals s 8)).
  { rewrite Fields by lia;apply memo_grow_start_base. }
  assert (Count:locals mid 8=mul (locals s 8) (W 2)).
  { rewrite Fields by lia;apply memo_grow_start_count. }
  assert (Inputs:forall x,(x<3)%nat -> locals mid x=locals s x).
  { intros x Small;rewrite Fields by lia;apply memo_grow_start_other;lia. }
  split;[exact Signal|split].
  - intros x Small;rewrite FinalFields by lia;apply Inputs;exact Small.
  - split;[rewrite FinalFields by lia;exact Epoch|split;[rewrite FinalFields by lia;exact Base|split]].
    + rewrite FinalFields by lia;exact Count.
    + split.
      * unfold memoRehashAt in Model;rewrite memo_grow_start_heap,memo_grow_start_cursor,memo_grow_start_base,
          memo_grow_start_count,memo_grow_start_live,memo_grow_start_other in Model by discriminate.
        unfold memoGrowAt;rewrite Nonzero,Capacity,Model,Memory,Epoch,Base,Count.
        rewrite FinalFields by lia;reflexivity.
      * rewrite Epoch,Base,Count,(Inputs 0%nat),(Inputs 1%nat) in Probe by lia;exact Probe.
Qed.
Print Assumptions memo_grow_block.
End AguaLArenaMemoGrowBlock.
