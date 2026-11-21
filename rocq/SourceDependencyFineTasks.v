(** depsWorker task values with separate claim/compute phases. Claims
    execute the actual typed modifyGet call. Pure chunk computation may
    be interleaved across workers; each task returns its own accumulator.
    This is a call-boundary coordinator, not a native task-manager model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCountCalls
 SourceDependencyFineClaims ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFineTasks.
Module R:=SourceSchedulerCountCalls.
Module C:=SourceDependencyFineClaims.
Section Tasks.
Context(Payload Value:Type).
Inductive Phase:=Ready|Held(index:nat)(item:Payload)|Done.
Record Worker:=mkWorker{phase:Phase;receipts:list(nat*Value)}.
Record State:=mkState{counter:R.Ref;workers:list Worker}.
Definition initial jobs:=mkState(SourceTypedRefProtocol.initial 0)(repeat(mkWorker Ready[])jobs).
Definition replace s w ref worker:=mkState ref(ExportRoundsSet.set Worker(workers s)w worker).
Definition claim(fine:list Payload)w s:=match nth_error(workers s)w with
 |Some worker=>match phase worker with
   |Ready=>match C.run w(counter s)with
     |Some(ref,inr index)=>let next:=match nth_error fine index with
       |Some item=>Held index item|None=>Done end in Some(replace s w ref(mkWorker next(receipts worker)))
     |_=>None end
   |_=>None end
 |None=>None end.
Definition compute(f:Payload->Value)w s:=match nth_error(workers s)w with
 |Some worker=>match phase worker with
   |Held index item=>Some(replace s w(counter s)(mkWorker Ready(receipts worker++[(index,f item)])))
   |_=>None end
 |None=>None end.
Inductive Action:=Claim(w:nat)|Compute(w:nat).
Definition step fine f action s:=match action with Claim w=>claim fine w s|Compute w=>compute f w s end.
Inductive Runs fine f:State->State->Prop:=
 |refl:forall s,Runs fine f s s
 |more:forall s action mid out,step fine f action s=Some mid->Runs fine f mid out->Runs fine f s out.
Definition finished s:=forallb(fun worker=>match phase worker with Done=>true|_=>false end)(workers s).
Definition gathered s:=concat(map receipts(workers s)).
Definition occupancy key worker:=count_occ Nat.eq_dec(map fst(receipts worker))key+
 match phase worker with Held index _=>if key=?index then 1 else 0|_=>0 end.
Definition total key ws:=fold_right(fun worker count=>occupancy key worker+count)0 ws.
End Tasks.
Arguments Ready {Payload}.
Arguments Held {Payload} _ _.
Arguments Done {Payload}.
End SourceDependencyFineTasks.
