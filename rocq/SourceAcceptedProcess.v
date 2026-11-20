(** The successful checkMain output phase, followed by the actual source
    run/main wrappers. This starts after checking and telemetry return;
    the earlier file acquisition and body effects are separate phases. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceAcceptedOutput SourceProcessEffects SourceProcessTraceFacts
 SourceProcessRun SourceProcessMain SourceProcessAcceptance.
Import ListNotations SourceProcessEffects SourceProcessTraceFacts.
Unset Implicit Arguments.
Module SourceAcceptedProcess.
Definition output mode count:Program nat:=bind(request GetStdout)(fun _=>
 bind(request(WriteStdout(SourceAcceptedOutput.line mode count)))(fun _=>Return 0)).
Definition outputTrace mode count:Trace:=[(GetStdout,inr tt);(WriteStdout(SourceAcceptedOutput.line mode count),inr tt)].
Definition trace mode count reply:Trace:=(MakeDrain,inr tt)::
 (SourceProcessRun.setupTrace++outputTrace mode count++SourceProcessMain.flushTrace++[(ReadDrain,inr tt);(CallDrain,reply)]).
Theorem no_exit mode count:NoExit(output mode count).
Proof. unfold output;apply no_exit_bind;[apply no_exit_request|intro;apply no_exit_bind;[apply no_exit_request|intro;exact I]]. Qed.
Theorem normal mode count events code:Runs(output mode count)events(Normal code)->
 code=0 /\ events=outputTrace mode count.
Proof.
 intro Run;destruct(base_request_bind_inv nat GetStdout _ events(Normal code)eq_refl Run)as[rest[Prefix Next]].
 destruct(request_bind_inv nat(WriteStdout(SourceAcceptedOutput.line mode count))_ rest(Normal code)Next)as[[last[Suffix Done]]|[e[_ Bad]]];[|discriminate].
 inversion Done;subst;split;reflexivity.
Qed.
Theorem writes mode count:Runs(output mode count)(outputTrace mode count)(Normal 0).
Proof. unfold output,outputTrace;cbn[request bind];repeat constructor. Qed.
Theorem main_success mode count reply:Runs(SourceProcessMain.main(output mode count))(trace mode count reply)(Halted 0).
Proof.
 unfold trace;pose proof(SourceProcessMain.run_exit(output mode count)
 (SourceProcessRun.setupTrace++outputTrace mode count)0 reply
 (SourceProcessRun.body_return(output mode count)(outputTrace mode count)0(writes mode count)))as Run.
 cbn[Nat.modulo]in Run;repeat rewrite app_assoc in *;exact Run.
Qed.
Theorem accepted mode count events:Runs(SourceProcessMain.main(output mode count))events(Halted 0)->
 exists reply,events=trace mode count reply.
Proof.
 intro Run;destruct(SourceProcessAcceptance.accepted(output mode count)events(no_exit mode count)
 ltac:(intros t c Body;pose proof(normal mode count t c Body)as[Equal _];lia)Run)as[bodyTrace[reply[Body Whole]]].
 pose proof(normal mode count bodyTrace 0 Body)as[_ Exact];subst bodyTrace;exists reply;exact Whole.
Qed.
End SourceAcceptedProcess.
Print Assumptions SourceAcceptedProcess.main_success.
Print Assumptions SourceAcceptedProcess.accepted.
