(** Source progress critical section: lock, actual protected Ref.modifyGet,
    at most one line write, and unlock. The count's Ref call executes the
    audited concrete protocol. Lock ownership is the source mutex contract;
    native BaseMutex refinement remains an explicit runtime boundary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceRefProtocol SourceRefHistory SourceRefCalls SourceRefAtomic SourceRefAtomicFacts.
Unset Implicit Arguments.
Module SourcePoolProgressCounter.
Module R:=SourceRefProtocol.
Module H:=SourceRefHistory.
Module A:=SourceRefAtomic.
Module F:=SourceRefAtomicFacts.
Inductive Phase:=Unlocked|Locked(w:nat)|Counted(w n:nat)|Written(w n:nat).
Record State:=mkState{count:nat;cell:R.State;phase:Phase;lastLine:nat}.
Definition initial:=mkState 0(R.initial 0)Unlocked 0.
Definition increment:=H.ModifyGet(fun n=>(S n,S n)).
Inductive Action:=Acquire(w:nat)|Bump(w:nat)|Write(w:nat)|Release(w:nat).
Inductive Event:=Acquired(w:nat)|Completed(w n:nat)|Line(w n:nat)|Released(w:nat).
Definition step action s:option(State*Event):=match action,phase s with
 |Acquire w,Unlocked=>Some(mkState(count s)(cell s)(Locked w)(lastLine s),Acquired w)
 |Bump w,Locked owner=>if w=?owner then match A.run w increment(cell s)with
   |None=>None|Some(ref,n)=>Some(mkState n ref(Counted w n)(lastLine s),Completed w n)end else None
 |Write w,Counted owner n=>if w=?owner then
   Some(mkState(count s)(cell s)(Written w n)n,Line w n)else None
 |Release w,Locked owner|Release w,Counted owner _|Release w,Written owner _=>if w=?owner then
   Some(mkState(count s)(cell s)Unlocked(lastLine s),Released w)else None
 |_,_=>None end.
Definition Good s:=R.Good(count s)(cell s) /\ F.AllQuiet(cell s) /\ lastLine s<=count s /\
 match phase s with Counted _ n=>n=count s /\ lastLine s<n|Written _ n=>n=count s /\ lastLine s=n|_=>True end.
Inductive Runs:State->list Event->State->Prop:=
 |refl:forall s,Runs s nil s
 |more:forall s mid out action event events,step action s=Some(mid,event)->Runs mid events out->Runs s(event::events)out.
End SourcePoolProgressCounter.
