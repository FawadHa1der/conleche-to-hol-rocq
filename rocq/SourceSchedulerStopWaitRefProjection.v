(** The stop/wait control reads and store arise from the actual
    reference linearization events. A completed get retains its sampled
    Boolean separately from its later branch. After a true store no new
    read event can return false, though an older retained reply may remain. *)
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerStopWaitProtocol.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitRefProjection.
Module P:=SourceTypedRefProtocol.
Module C:=SourceSchedulerStopWaitProtocol.
Theorem read flag(s:P.State bool unit)caller out worker reply:
 P.Good flag s->P.tick caller s=Some(out,P.Read worker reply)->reply=flag /\ P.Good flag out.
Proof.
 intros Good Tick;destruct(P.refinement bool unit flag s caller out(P.Read worker reply)Good Tick)as[next[[Read Same]After]].
 subst next;split;assumption.
Qed.
Theorem store flag(s:P.State bool unit)caller out notifier old:
 P.Good flag s->P.tick caller s=Some(out,P.Swapped notifier old true)->old=flag /\ P.Good true out.
Proof.
 intros Good Tick;destruct(P.refinement bool unit flag s caller out(P.Swapped notifier old true)Good Tick)as[next[[Old Same]After]].
 subst next;split;assumption.
Qed.
Theorem read_control zero control(s:P.State bool unit)caller out worker reply:
 C.worker control=C.ReadStop->P.Good(C.stopped control)s->P.tick caller s=Some(out,P.Read worker reply)->
 C.tick(C.WorkerStep zero)control=Some(C.next control(if reply then C.ReadTrue else C.ReadFalse)) /\ P.Good(C.stopped control)out.
Proof.
 intros At Good Tick;destruct(read _ s caller out worker reply Good Tick)as[Equal After].
 split;[unfold C.tick;rewrite At,Equal;reflexivity|exact After].
Qed.
Theorem store_control control(s:P.State bool unit)caller out notifier old:
 C.notifier control=C.Store->P.Good(C.stopped control)s->P.tick caller s=Some(out,P.Swapped notifier old true)->
 C.tick C.NotifierStep control=Some(C.mkState true(C.owner control)(C.worker control)C.AcquireSignal) /\ P.Good true out.
Proof.
 intros At Good Tick;split;[unfold C.tick;rewrite At;reflexivity|exact(proj2(store _ s caller out notifier old Good Tick))].
Qed.
Theorem read_after_stop(s:P.State bool unit)caller out worker reply:
 P.Good true s->P.tick caller s=Some(out,P.Read worker reply)->reply=true.
Proof. intros Good Tick;exact(proj1(read true s caller out worker reply Good Tick)). Qed.
End SourceSchedulerStopWaitRefProjection.
Print Assumptions SourceSchedulerStopWaitRefProjection.read_control.
Print Assumptions SourceSchedulerStopWaitRefProjection.store_control.
