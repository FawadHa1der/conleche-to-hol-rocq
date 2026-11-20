(** Serial installLoop's external effects and private timing state.  The
    source's single-thread-owned statistics reference is threaded explicitly;
    its update occurs after both clock reads on either checker outcome.
    The list is the unprocessed suffix of the source declaration array. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax CachedInstallDriver SourceDiagnosticInstall SourceDiagnosticInstallFold
 SourceDiagnosticFailure SourceStats SourceIOEffects SourceIOTraceFacts SourceIOControl SourceIORequestFacts SourceSerialHeartbeat.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceTimedInstall.
Module I:=SourceDiagnosticInstallFold.
Module F:=SourceDiagnosticFailure.
Module S:=SourceStats.
Local Opaque I.declStep.
Fixpoint loop immediate stride total t0(ds:list Declaration)index accumulator worker:
 Program(S.WStats*F.Result CachedInstallDriver.Accumulator):=match ds with
 |[]=>Return(worker,inr accumulator)
 |d::rest=>bind(SourceSerialHeartbeat.install stride(CachedInstallDriver.position accumulator)total d t0)(fun _=>
   bind(request MonoNanos)(fun ts=>match I.declStep immediate accumulator d with
    |inl error=>bind(request MonoNanos)(fun te=>Return(S.add worker index ts te,inl error))
    |inr next=>bind(request MonoNanos)(fun te=>loop immediate stride total t0 rest(S index)next(S.add worker index ts te))end))end.
Theorem normal immediate stride total t0 ds:forall index accumulator worker events finalStats verdict,
 Runs(loop immediate stride total t0 ds index accumulator worker)events(Normal(finalStats,verdict))->
 verdict=I.install immediate ds accumulator /\
 match verdict with inl _=>True|inr _=>S.n finalStats=S.n worker+length ds end.
Proof.
 induction ds as[|d rest IH];intros index accumulator worker events finalStats verdict Run;cbn[loop]in Run.
 - inversion Run;subst;split;[reflexivity|cbn[length];lia].
 - destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)as[u[before[after[Events[Heartbeat Clocks]]]]].
   destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Clocks)as[ts[first[E1[G1 Step]]]].
   destruct(I.declStep immediate accumulator d)as[error|next]eqn:Checked.
   + destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Step)as[te[last[E2[G2 Done]]]].
     inversion Done;subst;split;[cbn[I.install];rewrite Checked;reflexivity|exact I].
   + destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Step)as[te[last[E2[G2 Next]]]].
     destruct(IH(S index)next(S.add worker index ts te)last finalStats verdict Next)as[Result Count].
     split;[cbn[I.install];rewrite Checked;exact Result|].
     destruct verdict;[exact I|cbn[length];rewrite Count;cbn[S.add S.n];lia].
Qed.
Theorem no_exit immediate stride total t0 ds:forall index accumulator worker,
 NoExit(loop immediate stride total t0 ds index accumulator worker).
Proof.
 induction ds as[|d rest IH];intros index accumulator worker;cbn[loop];[constructor|].
 apply no_exit_bind;[apply SourceSerialHeartbeat.install_no_exit|intro].
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro ts].
 destruct(I.declStep immediate accumulator d);apply no_exit_bind;[apply(no_exit_request NatKind)|intro;constructor|
 apply(no_exit_request NatKind)|intro;apply IH].
Qed.
End SourceTimedInstall.
Print Assumptions SourceTimedInstall.normal.
Print Assumptions SourceTimedInstall.no_exit.
