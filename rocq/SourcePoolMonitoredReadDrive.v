(** Construct the actual finite live-reader transitions inside a heartbeat.
    This schedule lets the reporter run without intervening writes; arbitrary
    interleavings remain covered by the monitored invariants. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredSchedule
 SourcePoolLive SourcePoolLiveFacts SourcePoolLiveFinite SourcePoolHeartbeat SourcePhaseText.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredReadDrive.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module L:=SourcePoolLive.
Module F:=SourcePoolLiveFacts.
Module E:=SourcePoolLiveFinite.
Module A:=SourcePoolMonitoredSchedule.
Theorem drive fuel core fe pcs stride t0 w k n ms ns:forall s cursor started,
 T.phase(M.timed s)=T.Running started->nth_error(M.gates s)w=Some(M.Report k n ms ns cursor)->
 M.Runs core fe pcs stride t0 s[](M.setGate s w(M.Report k n ms ns(E.drive fuel ns(M.live s)cursor))).
Proof.
 induction fuel;intros s cursor started Phase Gate;cbn[E.drive].
 - rewrite(A.set_same _ _ _ Gate);constructor.
 - destruct(L.read ns(M.live s)cursor)as[[[next event]reading]|]eqn:Read.
   + set(mid:=M.setGate s w(M.Report k n ms ns next)).
     assert(Step:M.step core fe pcs stride t0(M.ReadLive w)s=Some(mid,[])).
     {unfold M.step;rewrite Phase;unfold M.pure,M.reportRead;rewrite Gate,Read;reflexivity. }
     pose proof(IHfuel mid next started Phase(A.set_at _ _ _ _ Gate))as Rest.
     unfold mid in Rest;cbn[M.live M.setGate]in Rest.
     rewrite A.set_twice in Rest.
     eapply M.more with(events:=[])(after:=[]);[exact Step|exact Rest].
   + rewrite(A.set_same _ _ _ Gate);constructor.
Qed.
Definition output pcs t0 n ms ns s cursor pc:=SourcePoolHeartbeat.line n(length pcs)pc ms t0
 (L.render ns(length(L.current(M.live s)))(SourcePhaseText.checkLabel pcs)(L.seen cursor)).
Theorem ready core fe pcs stride t0 w k n ms ns s cursor started pc:
 T.phase(M.timed s)=T.Running started->nth_error(M.gates s)w=Some(M.Report k n ms ns cursor)->
 F.Valid(M.live s)cursor->nth_error pcs k=Some pc->
 exists last,M.Runs core fe pcs stride t0 s[](M.setGate s w(M.Put k n(output pcs t0 n ms ns s last pc))) /\
 L.finished(M.live s)last=true.
Proof.
 intros Phase Gate Valid Pc.
 set(last:=E.drive(E.measure(M.live s)cursor)ns(M.live s)cursor).
 pose proof(E.complete(E.measure(M.live s)cursor)ns(M.live s)cursor Valid(PeanoNat.Nat.le_refl _))as Finished.
 assert(Read:L.read ns(M.live s)last=None)by(apply F.read_none;exact Finished).
 set(mid:=M.setGate s w(M.Report k n ms ns last)).
 assert(Get:nth_error(M.gates mid)w=Some(M.Report k n ms ns last))by(exact(A.set_at _ _ _ _ Gate)).
 assert(Step:M.step core fe pcs stride t0(M.ReadLive w)mid=
 Some(M.setGate mid w(M.Put k n(output pcs t0 n ms ns s last pc)),[])).
 {unfold M.step;change(T.phase(M.timed mid))with(T.phase(M.timed s));rewrite Phase.
  unfold M.pure,M.reportRead;rewrite Get;change(M.live mid)with(M.live s);rewrite Read,Pc;reflexivity. }
 exists last;split;[|exact Finished].
 pose proof(A.one _ _ _ _ _ _ _ _ _ Step)as End;unfold mid in End;rewrite A.set_twice in End.
 exact(A.trans _ _ _ _ _ _ _ _ _ _ (drive(E.measure(M.live s)cursor)core fe pcs stride t0 w k n ms ns s cursor started Phase Gate)End).
Qed.
End SourcePoolMonitoredReadDrive.
Print Assumptions SourcePoolMonitoredReadDrive.ready.
