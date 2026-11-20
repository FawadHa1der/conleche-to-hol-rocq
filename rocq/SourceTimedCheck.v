(** Source checkLoop's worker-local execution: two nanosecond reads per
    attempted check, a success-only heartbeat, and the exact first rich
    error.  Task creation/join is a separate caller-level effect. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import CachedPending SourceDiagnosticCheckFold SourceDiagnosticFailure
 SourceStats SourceIOEffects SourceIOTraceFacts SourceIOControl SourceIORequestFacts SourceSerialHeartbeat.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceTimedCheck.
Module C:=SourceDiagnosticCheckFold.
Module F:=SourceDiagnosticFailure.
Module S:=SourceStats.
Local Opaque C.fresh.
Fixpoint loop core stride total t0 fe(pcs:list CachedPending.Pending)index worker:
 Program(S.WStats*F.Result unit):=match pcs with
 |[]=>Return(worker,inr tt)
 |pc::rest=>bind(request MonoNanos)(fun ts=>match C.fresh core fe pc with
   |inl error=>bind(request MonoNanos)(fun te=>Return(S.add worker index ts te,inl error))
   |inr _=>bind(request MonoNanos)(fun te=>
     bind(SourceSerialHeartbeat.check stride(S index)total pc t0)(fun _=>
     loop core stride total t0 fe rest(S index)(S.add worker index ts te)))end)end.
Theorem normal core stride total t0 fe pcs:forall index worker events finalStats verdict,
 Runs(loop core stride total t0 fe pcs index worker)events(Normal(finalStats,verdict))->
 verdict=C.walk core fe pcs /\
 match verdict with inl _=>True|inr _=>S.n finalStats=S.n worker+length pcs end.
Proof.
 induction pcs as[|pc rest IH];intros index worker events finalStats verdict Run;cbn[loop]in Run.
 - inversion Run;subst;split;[reflexivity|cbn[length];lia].
 - destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Run)as[ts[first[E1[G1 Step]]]].
   destruct(C.fresh core fe pc)as[error|[]]eqn:Checked.
   + destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Step)as[te[last[E2[G2 Done]]]].
     inversion Done;subst;split;[cbn[C.walk];rewrite Checked;reflexivity|exact I].
   + destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Step)as[te[last[E2[G2 Heartbeat]]]].
     destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Heartbeat)as[u[before[after[Events[Printed Next]]]]].
     destruct(IH(S index)(S.add worker index ts te)after finalStats verdict Next)as[Result Count].
     split;[cbn[C.walk];rewrite Checked;exact Result|].
     destruct verdict;[exact I|cbn[length];rewrite Count;cbn[S.add S.n];lia].
Qed.
Theorem no_exit core stride total t0 fe pcs:forall index worker,
 NoExit(loop core stride total t0 fe pcs index worker).
Proof.
 induction pcs as[|pc rest IH];intros index worker;cbn[loop];[constructor|].
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro ts].
 destruct(C.fresh core fe pc);apply no_exit_bind;[apply(no_exit_request NatKind)|intro;constructor|
 apply(no_exit_request NatKind)|intro te].
 apply no_exit_bind;[apply SourceSerialHeartbeat.check_no_exit|intro;apply IH].
Qed.
End SourceTimedCheck.
Print Assumptions SourceTimedCheck.normal.
Print Assumptions SourceTimedCheck.no_exit.
