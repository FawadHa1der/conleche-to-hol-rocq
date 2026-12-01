(** Shared live-reference execution with one residual source program per
    actor. Calls, reference ticks and returned answers are separate steps.
    A read continuation receives only its actual protocol result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveCommands SourceLiveReferenceWrites SourceLiveReferenceArray
 SourceTypedRefProtocol SourceTypedRefHistory ExportRoundsSet.
Unset Implicit Arguments.
Module SourceLiveMachine.
Module C:=SourceLiveCommands.
Module W:=SourceLiveReferenceWrites.
Module A:=SourceLiveReferenceArray.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Definition refs field s:=match field with C.Current=>W.current s|C.Start=>W.starts s end.
Definition replace field s out:=match field with
 |C.Current=>W.mkState out(W.starts s)|C.Start=>W.mkState(W.current s)out end.
Definition update field index s cell:=replace field s(ExportRoundsSet.set A.Ref(refs field s)index cell).
Section Result.
Context(T:Type).
Inductive Control:=Running(program:C.Program T)
 |Reading(field:C.Field)(index:nat)(next:option nat->C.Program T)
 |Loading(field:C.Field)(index:nat)(next:nat->C.Program T)
 |Writing(field:C.Field)(index value:nat)(next:C.Program T).
Record State:=state{live:W.State;actors:nat->Control}.
Definition local s owner next:=state(live s)(fun who=>if who=?owner then next else actors s who).
Definition changed s field index cell:=state(update field index(live s)cell)(actors s).
Definition pending control field index:=match control with
 |Reading f i _|Loading f i _|Writing f i _ _=>f=field /\ i=index
 |_=>False end.
Inductive Step:State->State->Prop:=
 |get_missing:forall s owner field index next,
   actors s owner=Running(C.Get field index next)->nth_error(refs field(live s))index=None->
   Step s(local s owner(Running(next None)))
 |get_call:forall s owner field index next cell out,
   actors s owner=Running(C.Get field index next)->nth_error(refs field(live s))index=Some cell->
   H.invoke nat unit owner H.Get cell=Some out->
   Step s(local(changed s field index out)owner(Reading field index next))
 |get_return:forall s owner field index next cell value,
   actors s owner=Reading field index next->nth_error(refs field(live s))index=Some cell->
   P.threads cell owner=P.Returned(inl value)->Step s(local s owner(Running(next(Some value))))
 |load_call:forall s owner field index next cell out,
   actors s owner=Running(C.Load field index next)->nth_error(refs field(live s))index=Some cell->
   H.invoke nat unit owner H.Get cell=Some out->
   Step s(local(changed s field index out)owner(Loading field index next))
 |load_return:forall s owner field index next cell value,
   actors s owner=Loading field index next->nth_error(refs field(live s))index=Some cell->
   P.threads cell owner=P.Returned(inl value)->Step s(local s owner(Running(next value)))
 |set_missing:forall s owner field index value next,
   actors s owner=Running(C.Store field index value next)->nth_error(refs field(live s))index=None->
   Step s(local s owner(Running next))
 |set_call:forall s owner field index value next cell out,
   actors s owner=Running(C.Store field index value next)->nth_error(refs field(live s))index=Some cell->
   H.invoke nat unit owner(H.Swap value)cell=Some out->
   Step s(local(changed s field index out)owner(Writing field index value next))
 |set_return:forall s owner field index value next cell old,
   actors s owner=Writing field index value next->nth_error(refs field(live s))index=Some cell->
   P.threads cell owner=P.Returned(inl old)->Step s(local s owner(Running next))
 |tick:forall s owner field index cell out event,
   pending(actors s owner)field index->nth_error(refs field(live s))index=Some cell->
   P.tick owner cell=Some(out,event)->Step s(changed s field index out).
Inductive Trace:State->list State->State->Prop:=
 |done:forall s,Trace s(s::nil)s
 |more:forall s mid visits out,Step s mid->Trace mid visits out->Trace s(s::visits)out.
End Result.
End SourceLiveMachine.
