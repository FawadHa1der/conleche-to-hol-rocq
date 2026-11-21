(** Source MonadFinally ordering used by Std.Mutex.atomically. Capture the
    protected computation's IO outcome, run cleanup exactly once, then
    restore that outcome. Cleanup exceptions are not caught and retried. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceIOEffects SourceIOTraceFacts SourceIOControl SourceIOPanic SourceDedicatedIO.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceIOFinally.
Definition run{A}(body:Program A)(cleanup:Program unit):Program A:=
 bind(SourceDedicatedIO.await body)(fun result=>bind cleanup(fun _=>
 match result with inl error=>Raise error|inr value=>Return value end)).
Theorem returned A(body:Program A)cleanup before value after:
 Runs body before(Normal value)->Runs cleanup after(Normal tt)->
 Runs(run body cleanup)(before++after)(Normal value).
Proof.
 intros Body Cleanup;unfold run.
 rewrite <-(app_nil_r after);eapply bind_normal.
 - apply SourceDedicatedIO.observed;constructor;exact Body.
 - eapply bind_normal;[exact Cleanup|constructor].
Qed.
Theorem raised A(body:Program A)cleanup before error after:
 Runs body before(Fault error)->Runs cleanup after(Normal tt)->
 Runs(run body cleanup)(before++after)(Fault error).
Proof.
 intros Body Cleanup;unfold run.
 rewrite <-(app_nil_r after);eapply bind_normal.
 - apply SourceDedicatedIO.observed;constructor;exact Body.
 - eapply bind_normal;[exact Cleanup|constructor].
Qed.
Theorem normal A(body:Program A)cleanup events value:
 Runs(run body cleanup)events(Normal value)->
 exists before after,events=before++after /\ Runs body before(Normal value) /\ Runs cleanup after(Normal tt).
Proof.
 intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)
 as[result[before[rest[Events[Body Tail]]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Tail)
 as[[][after[last[Rest[Cleanup Final]]]]].
 destruct result as[error|returned];[inversion Final|].
 inversion Final;subst returned last;rewrite app_nil_r in Rest;subst rest.
 pose proof(SourceDedicatedIO.completed _ _ _ _ Body)as Complete.
 inversion Complete;subst;exists before,after;split;[reflexivity|split;assumption].
Qed.
Theorem cleanup_error A(body:Program A)cleanup before result after error:
 SourceDedicatedIO.Completed body before result->Runs cleanup after(Fault error)->
 Runs(run body cleanup)(before++after)(Fault error).
Proof.
 intros Body Cleanup;unfold run;eapply bind_normal.
 - apply SourceDedicatedIO.observed;exact Body.
 - apply bind_fault;exact Cleanup.
Qed.
Theorem no_exit A(body:Program A)cleanup:NoExit body->NoExit cleanup->NoExit(run body cleanup).
Proof.
 intros Body Cleanup;apply no_exit_bind;[apply SourceDedicatedIO.no_exit;exact Body|intro result].
 apply no_exit_bind;[exact Cleanup|intro;destruct result;constructor].
Qed.
Theorem panic A(body:Program A)cleanup events message:SourceIOPanic.Aborts body events message->
 SourceIOPanic.Aborts(run body cleanup)events message.
Proof. intro Abort;apply SourceIOPanic.bind_abort;apply SourceDedicatedIO.panic;exact Abort. Qed.
End SourceIOFinally.
Print Assumptions SourceIOFinally.normal.
Print Assumptions SourceIOFinally.raised.
Print Assumptions SourceIOFinally.cleanup_error.
Print Assumptions SourceIOFinally.panic.
