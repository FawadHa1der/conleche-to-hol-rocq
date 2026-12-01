(** A completed literal live-report program yields exactly the summary
    computed from its separate current/start answers, even when those
    answers came from different instants of the shared execution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveCommands SourceLiveCommandHistory SourceLiveMachine
 SourceLiveMachineInvariant SourceLiveReferenceWrites SourcePoolLive.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiveCommandReport.
Module C:=SourceLiveCommands.
Module H:=SourceLiveCommandHistory.
Module L:=SourcePoolLive.
Lemma returned T(value:T)events out:H.Runs T(C.Return value)events(C.Return out)->events=[] /\ out=value.
Proof. intro Run;inversion Run;subst;[split;reflexivity|match goal with S:H.Step _ (C.Return _) _ _|-_=>inversion S end]. Qed.
Lemma load_inv T field index next events(value:T):
 H.Runs T(C.Load field index next)events(C.Return value)->exists answer tail,
 events=H.Read field index(Some answer)::tail /\ H.Runs T(next answer)tail(C.Return value).
Proof. intro Run;inversion Run;subst;match goal with S:H.Step _ (C.Load _ _ _) _ _|-_=>inversion S;subst end;eexists;eexists;split;[reflexivity|eassumption]. Qed.
Lemma get_inv T field index next events(value:T):
 H.Runs T(C.Get field index next)events(C.Return value)->exists answer tail,
 events=H.Read field index answer::tail /\ H.Runs T(next answer)tail(C.Return value).
Proof. intro Run;inversion Run;subst;match goal with S:H.Step _ (C.Get _ _ _) _ _|-_=>inversion S;subst end;eexists;eexists;split;[reflexivity|eassumption]. Qed.
Inductive Reads now:nat->nat->L.Summary->list H.Event->L.Summary->Prop:=
 |done:forall index summary,Reads now 0 index summary[]summary
 |quiet:forall remaining index summary events final,
   Reads now remaining(S index)summary events final->
   Reads now(S remaining)index summary(H.Read C.Current index(Some 0)::events)final
 |active:forall remaining index summary key start events final,
   Reads now remaining(S index)(L.add(S key)(match start with Some time=>time|None=>now end)summary)events final->
   Reads now(S remaining)index summary(H.Read C.Current index(Some(S key))::H.Read C.Start index start::events)final.
Theorem summary now remaining:forall index before events after,
 H.Runs L.Summary(C.reportLoop now remaining index before)events(C.Return after)->
 Reads now remaining index before events after.
Proof.
 induction remaining as[|remaining IH];intros index before events after Run;cbn[C.reportLoop]in Run.
 - destruct(returned L.Summary before events after Run)as[Events Result];subst;constructor.
 - destruct(load_inv L.Summary C.Current index _ events after Run)as[current[tail[Events Tail]]];subst events.
   destruct current as[|key].
   + apply quiet;apply IH;exact Tail.
   + destruct(get_inv L.Summary C.Start index _ tail after Tail)as[start[rest[Events Rest]]];subst tail.
     apply active;apply IH;exact Rest.
Qed.
Theorem rendered now count label remaining:forall index before events text,
 H.Runs(list nat)(C.bind L.Summary(list nat)(C.reportLoop now remaining index before)
  (fun final=>C.Return(L.render now count label final)))events(C.Return text)->
 exists final,Reads now remaining index before events final /\ text=L.render now count label final.
Proof.
 induction remaining as[|remaining IH];intros index before events text Run;cbn[C.reportLoop C.bind]in Run.
 - destruct(returned(list nat)(L.render now count label before)events text Run)as[Events Result].
   subst events;exists before;split;[constructor|exact Result].
 - destruct(load_inv(list nat)C.Current index _ events text Run)as[current[tail[Events Tail]]];subst events.
   destruct current as[|key].
   + destruct(IH(S index)before tail text Tail)as[final[Rest Render]].
     exists final;split;[apply quiet;exact Rest|exact Render].
   + destruct(get_inv(list nat)C.Start index _ tail text Tail)as[start[rest[Events Rest]]];subst tail.
     destruct(IH(S index)(L.add(S key)(match start with Some time=>time|None=>now end)before)rest text Rest)
      as[final[Read Render]].
     exists final;split;[apply active;exact Read|exact Render].
Qed.
Theorem report now count label events text:H.Runs(list nat)(C.report now count label)events(C.Return text)->
 exists final,Reads now count 0 L.empty events final /\ text=L.render now count label final.
Proof. apply rendered. Qed.
Theorem interleaved who now label before visits after text:
 SourceLiveMachine.Trace(list nat)before visits after->
 SourceLiveMachine.actors(list nat)before who=SourceLiveMachine.Running(list nat)
  (C.report now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live(list nat)before)))label)->
 SourceLiveMachine.actors(list nat)after who=SourceLiveMachine.Running(list nat)(C.Return text)->
 exists events final,
 Reads now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live(list nat)before)))0 L.empty events final /\
 text=L.render now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live(list nat)after)))label final.
Proof.
 intros Actual Entered Returned.
 destruct(H.history(list nat)before visits after Actual who)as[events Program].
 rewrite Entered,Returned in Program;cbn[H.erase]in Program.
 destruct(report now _ label events text Program)as[final[Read Render]].
 destruct(SourceLiveMachineInvariant.trace_sizes(list nat)before visits after Actual)as[Current Start].
 exists events,final;split;[exact Read|rewrite Current;exact Render].
Qed.
End SourceLiveCommandReport.
