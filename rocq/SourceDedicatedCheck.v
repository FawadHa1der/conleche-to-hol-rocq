(** The exact jobs<=1 check-worker outcome conversion.  An IO failure
    discards worker statistics and becomes the source internal error at
    position zero; an ordinary checker failure retains its diagnostics. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDiagnosticFailure SourceDiagnosticCheckFold SourceStats SourceDriverDiagnostic
 SourceIOEffects SourceIOTraceFacts SourceIOControl SourceDedicatedIO SourceTimedCheck.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceDedicatedCheck.
Module S:=SourceStats.
Module F:=SourceDiagnosticFailure.
Module D:=SourceDriverDiagnostic.
Definition result(reply:Text+(S.WStats*F.Result unit)):(S.WStats*D.Result unit):=match reply with
 |inl error=>(S.empty,inl(D.workerFailure error))
 |inr(stats,checked)=>(stats,D.fromCheck checked)end.
Definition run core stride total t0 fe pcs:=bind(SourceDedicatedIO.await(SourceTimedCheck.loop core stride total t0 fe pcs 0 S.empty))
 (fun reply=>Return(result reply)).
Theorem normal core stride total t0 fe pcs events stats verdict:
 Runs(run core stride total t0 fe pcs)events(Normal(stats,verdict))->
 (exists checked,Runs(SourceTimedCheck.loop core stride total t0 fe pcs 0 S.empty)events(Normal(stats,checked)) /\ verdict=D.fromCheck checked) \/
 (exists error,Runs(SourceTimedCheck.loop core stride total t0 fe pcs 0 S.empty)events(Fault error) /\ stats=S.empty /\ verdict=inl(D.workerFailure error)).
Proof.
 intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)as[reply[before[after[Events[Await Done]]]]].
 pose proof(SourceDedicatedIO.completed _ _ _ _ Await)as Completed.
 destruct Completed as[trace[worker checked]Body|trace error Body];cbn[result]in Done;inversion Done;subst;
 rewrite app_nil_r;[left;exists checked;split;[exact Body|reflexivity]|right;exists error;repeat split;exact Body].
Qed.
Theorem accepted core stride total t0 fe pcs events stats:
 Runs(run core stride total t0 fe pcs)events(Normal(stats,inr tt))->
 SourceDiagnosticCheckFold.walk core fe pcs=inr tt.
Proof.
 intro Run;destruct(normal core stride total t0 fe pcs events stats(inr tt)Run)
 as[[checked[Body Equal]]|[error[Body[Empty Bad]]]];[|discriminate].
 symmetry in Equal;apply D.accepted in Equal;subst checked.
 destruct(SourceTimedCheck.normal core stride total t0 fe pcs 0 S.empty events stats(inr tt)Body)as[Checked Count].
 symmetry;exact Checked.
Qed.
Theorem no_exit core stride total t0 fe pcs:NoExit(run core stride total t0 fe pcs).
Proof. apply no_exit_bind;[apply SourceDedicatedIO.no_exit;apply SourceTimedCheck.no_exit|intro;constructor]. Qed.
End SourceDedicatedCheck.
Print Assumptions SourceDedicatedCheck.normal.
Print Assumptions SourceDedicatedCheck.accepted.
