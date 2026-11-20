(** Exit-zero inversion for the real source wrapper. Ordinary body verdicts
    are 0..3 and do not themselves call process exit. These premises are
    explicit here and are discharged separately for concrete body paths. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceProcessEffects SourceProcessTraceFacts SourceProcessRun SourceProcessMain.
Import ListNotations SourceProcessEffects SourceProcessTraceFacts.
Unset Implicit Arguments.
Module SourceProcessAcceptance.
Lemma eprintln_no_exit text:NoExit(SourceProcessRun.eprintln text).
Proof. unfold SourceProcessRun.eprintln;apply no_exit_bind;[apply no_exit_request|intro;apply no_exit_request]. Qed.
Lemma setup_no_exit:NoExit SourceProcessRun.setup.
Proof.
 unfold SourceProcessRun.setup;apply no_exit_catch.
 - apply no_exit_bind;[apply no_exit_request|intro;apply no_exit_bind;[apply no_exit_request|intro;exact I]].
 - intro error;unfold SourceProcessRun.setupHandler;apply no_exit_bind;[apply eprintln_no_exit|intro;exact I].
Qed.
Lemma internal_no_exit error:NoExit(SourceProcessRun.internal error).
Proof.
 unfold SourceProcessRun.internal;apply no_exit_bind;[apply no_exit_catch;[apply eprintln_no_exit|intro;exact I]|intro;exact I].
Qed.
Theorem run_no_exit body:NoExit body->NoExit(SourceProcessRun.run body).
Proof.
 intro Body;unfold SourceProcessRun.run;apply no_exit_bind;[exact setup_no_exit|intros[];[apply no_exit_catch;[exact Body|apply internal_no_exit]|exact I]].
Qed.
Theorem run_code body:
 (forall trace code,Runs body trace(Normal code)->code<4)->
 forall trace code,Runs(SourceProcessRun.run body)trace(Normal code)->code<4.
Proof.
 intros Bound trace code Run;destruct(Nat.eq_dec code 3)as[Equal|Different];[lia|].
 destruct(SourceProcessRun.normal_body body trace code Different Run)as[bodyTrace[_ Body]];apply(Bound bodyTrace code Body).
Qed.
Theorem main_exit body trace status:
 NoExit body->(forall bodyTrace code,Runs body bodyTrace(Normal code)->code<4)->
 Runs(SourceProcessMain.main body)trace(Halted status)->
 exists code runTrace reply,
 Runs(SourceProcessRun.run body)runTrace(Normal code) /\ status=code /\ code<4 /\
 trace=(MakeDrain,inr tt)::(runTrace++SourceProcessMain.flushTrace++[(ReadDrain,inr tt);(CallDrain,reply)]).
Proof.
 intros NoEarly Bound Run.
 destruct(base_request_bind_inv nat MakeDrain _ trace(Halted status)eq_refl Run)as[rest[Prefix Next]].
 destruct(bind_inv nat nat(SourceProcessRun.run body)SourceProcessMain.finish rest(Halted status)Next)
 as[[code[before[after[Equal[First Last]]]]]|[[e[Bad _]]|[n[Same Early]]]];[|discriminate|].
 - destruct(SourceProcessMain.finish_exit code after status Last)as[Status[reply Suffix]].
   pose proof(run_code body Bound before code First)as Small.
   assert(Code:status=code)by(rewrite Status,Nat.mod_small;lia).
   exists code,before,reply;split;[exact First|split;[exact Code|split;[exact Small|rewrite Prefix,Equal,Suffix;reflexivity]]].
 - exfalso;eapply no_exit;[apply run_no_exit;exact NoEarly|exact Early].
Qed.
Theorem accepted body trace:
 NoExit body->(forall bodyTrace code,Runs body bodyTrace(Normal code)->code<4)->
 Runs(SourceProcessMain.main body)trace(Halted 0)->
 exists bodyTrace reply,Runs body bodyTrace(Normal 0) /\
 trace=(MakeDrain,inr tt)::(SourceProcessRun.setupTrace++bodyTrace++SourceProcessMain.flushTrace++[(ReadDrain,inr tt);(CallDrain,reply)]).
Proof.
 intros NoEarly Bound Run;destruct(main_exit body trace 0 NoEarly Bound Run)as[code[runTrace[reply[Result[Equal[Small Trace]]]]]].
 subst code;destruct(SourceProcessRun.normal_body body runTrace 0 ltac:(lia)Result)as[bodyTrace[Prefix Body]].
 exists bodyTrace,reply;split;[exact Body|rewrite Trace,Prefix;repeat rewrite app_assoc;reflexivity].
Qed.
End SourceProcessAcceptance.
Print Assumptions SourceProcessAcceptance.main_exit.
Print Assumptions SourceProcessAcceptance.accepted.
