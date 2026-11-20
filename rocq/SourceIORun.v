(** Main.run with a typed, potentially unbounded IO body.  The already
    checked environment setup and best-effort error printer are embedded
    exactly; neither catch boundary turns a body failure into exit zero. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceProcessEffects SourceProcessTraceFacts SourceProcessRun
 SourceIOEffects SourceIOTraceFacts SourceIOControl.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceIORun.
Module P:=SourceProcessEffects.
Definition internal error:=embed(SourceProcessRun.internal error).
Definition run(body:Program nat):=bind(embed SourceProcessRun.setup)
 (fun ready=>if ready then catch body internal else Return 3).
Definition setupTrace:=map embedEvent SourceProcessRun.setupTrace.
Theorem normal_body body trace code:code<>3->Runs(run body)trace(Normal code)->
 exists bodyTrace,trace=setupTrace++bodyTrace /\ Runs body bodyTrace(Normal code).
Proof.
 intros Different Run;unfold run in Run.
 destruct(bind_normal_inv _ _ _ _ _ _ Run)as[ready[before[after[Events[Setup Next]]]]].
 destruct ready;[|inversion Next;subst;contradiction].
 destruct(embed_inv _ _ _ _ Setup)as[old[Before Ready]].
 pose proof(SourceProcessRun.setup_ready old Ready)as Old;subst old;change(before=setupTrace)in Before;subst before.
 destruct(catch_inv _ _ _ _ _ Next)as[[value[Equal Body]]|[[error[first[last[Equal[Body Handler]]]]]|[exited[Bad _]]]].
 - inversion Equal;subst value;exists after;split;assumption.
 - destruct(embed_inv _ _ _ _ Handler)as[old[Last Failed]].
   pose proof(SourceProcessRun.internal_code error old code Failed);contradiction.
 - discriminate.
Qed.
Theorem body_return body trace code:Runs body trace(Normal code)->
 Runs(run body)(setupTrace++trace)(Normal code).
Proof.
 intro Run;unfold run;apply(bind_normal _ _ _ _ setupTrace true trace(Normal code)).
 - apply embed_runs;exact SourceProcessRun.setup_succeeds.
 - apply catch_normal;exact Run.
Qed.
Lemma setup_no_exit:SourceProcessTraceFacts.NoExit SourceProcessRun.setup.
Proof.
 unfold SourceProcessRun.setup,SourceProcessRun.setupHandler,SourceProcessRun.eprintln.
 apply SourceProcessTraceFacts.no_exit_catch.
 - apply SourceProcessTraceFacts.no_exit_bind;[apply SourceProcessTraceFacts.no_exit_request|intro].
   apply SourceProcessTraceFacts.no_exit_bind;[apply SourceProcessTraceFacts.no_exit_request|intro;exact I].
 - intro error;apply SourceProcessTraceFacts.no_exit_bind;[|intro;exact I].
   apply SourceProcessTraceFacts.no_exit_bind;[apply SourceProcessTraceFacts.no_exit_request|intro;apply SourceProcessTraceFacts.no_exit_request].
Qed.
Lemma internal_no_exit error:NoExit(internal error).
Proof.
 apply no_exit_embed;unfold SourceProcessRun.internal,SourceProcessRun.eprintln.
 apply SourceProcessTraceFacts.no_exit_bind;[|intro;exact I].
 apply SourceProcessTraceFacts.no_exit_catch;[|intro;exact I].
 apply SourceProcessTraceFacts.no_exit_bind;[apply SourceProcessTraceFacts.no_exit_request|intro;apply SourceProcessTraceFacts.no_exit_request].
Qed.
Theorem run_no_exit body:NoExit body->NoExit(run body).
Proof.
 intro Good;apply no_exit_bind;[apply no_exit_embed;exact setup_no_exit|].
 intros[];[apply no_exit_catch;[exact Good|apply internal_no_exit]|constructor].
Qed.
End SourceIORun.
Print Assumptions SourceIORun.normal_body.
Print Assumptions SourceIORun.run_no_exit.
