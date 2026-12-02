(** The actual two-store bucket append is its precise memory transformer. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistBucketMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistBucketMemory.
Unset Implicit Arguments.
Module AguaLHoistBucketAppend.
Definition headAddress:=Binary BSub(Binary BAdd(Var 2)(Var 6))(Const(W 1)).
Definition tailAddress:=Binary BSub(Binary BAdd(Var 3)(Var 6))(Const(W 1)).
Definition nextAddress:=Binary BSub(Binary BAdd(Var 4)(Ld64 200 tailAddress))(Const(W 1)).
Definition nextValue:=Binary BAdd(Var 5)(Const(W 1)).
Definition body:=Seq(Ite(Compare Eq(Ld64 200 headAddress)(Const(W 0)))
 (St64 200 headAddress nextValue)(St64 200 nextAddress nextValue))(St64 200 tailAddress nextValue).
Local Opaque U W add sub readWord set64 eqb bound.
Theorem execution p k s signal final:
 step p k body s=Ok(signal,final)->
 signal=Normal/\final=State(appendMemory(heap s)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(locals s 6))(locals s).
Proof.
 destruct s as[m l];cbn[heap locals];intro Run.
 cbn[body headAddress tailAddress nextAddress nextValue step evalC evalE evalCmp evalBin bind heap locals]in Run.
 destruct(ld64 m(tier0 200)(sub(add(l 2%nat)(l 6%nat))(W 1)))as[first|error]eqn:Head;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Head)as ReadHead.
 destruct(eqb first(W 0))eqn:Empty;cbn[step evalE evalBin bind heap locals]in Run.
 - destruct(bound(sub(add(l 2%nat)(l 6%nat))(W 1))(words m(tier0 200)))eqn:HeadRoom;cbn[bind step evalE evalBin heap locals setHeap]in Run;[|discriminate].
   destruct(bound(sub(add(l 3%nat)(l 6%nat))(W 1))(words(set64 m(tier0 200)(sub(add(l 2%nat)(l 6%nat))(W 1))(add(l 5%nat)(W 1)))(tier0 200)))eqn:TailRoom;
    cbn[bind]in Run;[|discriminate].
   injection Run as Signal Final;subst signal final;split;[reflexivity|].
   unfold appendMemory,bucketCell;rewrite ReadHead,Empty;reflexivity.
 - destruct(ld64 m(tier0 200)(sub(add(l 3%nat)(l 6%nat))(W 1)))as[last|error]eqn:Tail;cbn[bind]in Run;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ Tail)as ReadTail.
   destruct(bound(sub(add(l 4%nat)last)(W 1))(words m(tier0 200)))eqn:NextRoom;cbn[bind step evalE evalBin heap locals setHeap]in Run;[|discriminate].
   destruct(bound(sub(add(l 3%nat)(l 6%nat))(W 1))(words(set64 m(tier0 200)(sub(add(l 4%nat)last)(W 1))(add(l 5%nat)(W 1)))(tier0 200)))eqn:TailRoom;
    cbn[bind]in Run;[|discriminate].
   injection Run as Signal Final;subst signal final;split;[reflexivity|].
   unfold appendMemory,bucketCell;rewrite ReadHead,Empty,ReadTail;reflexivity.
Qed.
End AguaLHoistBucketAppend.
Print Assumptions AguaLHoistBucketAppend.execution.
