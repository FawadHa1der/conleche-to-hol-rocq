(** Concrete value-level state of the stop/wait handshake. The count
    branch reads a real reference, and the mutex owner is projected from
    the shared primitive state. Other callers remain present in both
    references and in the mutex. Complete worker-program placement and
    native primitive refinement are separate obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerMutex
 SourceSchedulerStopWaitProtocol SourceSchedulerStopWaitMutexProjection.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitState.
Module P:=SourceTypedRefProtocol.
Module M:=SourceSchedulerMutex.
Module C:=SourceSchedulerStopWaitProtocol.
Module MP:=SourceSchedulerStopWaitMutexProjection.
Record State:=mkState{stop:P.State bool unit;count:P.State nat unit;
 mutex:M.State;flag:bool;worker:C.Worker;notifier:C.Notifier}.
Definition initial n:=mkState(P.initial false)(P.initial n)M.initial false C.Acquire C.Store.
Definition project w n s:=C.mkState(flag s)(MP.owner w n(mutex s))(worker s)(notifier s).
Definition with_stop s out value wp np:=mkState out(count s)(mutex s)value wp np.
Definition with_count s out wp:=mkState(stop s)out(mutex s)(flag s)wp(notifier s).
Definition with_mutex s out wp np:=mkState(stop s)(count s)out(flag s)wp np.
Definition next s wp:=with_mutex s(mutex s)wp(notifier s).
Definition Resources s:=P.Good(flag s)(stop s) /\ (exists value,P.Good value(count s)) /\ M.Valid(mutex s).
Definition SleepMatches w s:=M.threads(mutex s)w=M.Sleeping <-> worker s=C.Sleeping.
Definition Edge before after:=before=after \/ exists side,C.tick side before=Some after.
Theorem initialized n:Resources(initial n).
Proof. split;[apply P.initial_good|split;[exists n;apply P.initial_good|apply M.initialized]]. Qed.
Theorem initial_sleep w n:SleepMatches w(initial n).
Proof. split;discriminate. Qed.
Theorem initial_projection w n value:project w n(initial value)=C.initial.
Proof. reflexivity. Qed.
Theorem edge_good before after:Edge before after->C.good before=true->C.good after=true.
Proof. intros [Equal|[side Tick]] Good;[subst after;exact Good|eapply C.one;eassumption]. Qed.
Theorem edge_trace before after:Edge before after->exists events,C.Runs before events after.
Proof. intros [Equal|[side Tick]];[subst after;exists[];constructor|exists[side];eapply C.more;[exact Tick|constructor]]. Qed.
End SourceSchedulerStopWaitState.
Print Assumptions SourceSchedulerStopWaitState.initialized.
