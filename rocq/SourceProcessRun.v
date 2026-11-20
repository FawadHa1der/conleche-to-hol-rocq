(** Main.run's actual two exception boundaries. A setup diagnostic can
    itself throw; the body diagnostic is best-effort. BaseIO requests do
    not fabricate IO.Error replies. Native panic/abort is a separate
    non-verdict execution, outside these finite normal IO traces. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import ScanTypes SourceProcessEffects SourceProcessTraceFacts.
Import ListNotations SourceProcessEffects SourceProcessTraceFacts.
Unset Implicit Arguments.
Module SourceProcessRun.
Definition lit:=ScanTypes.bytes.
Definition eprintln(text:Text):Program unit:=bind(request GetStderr)(fun _=>request(WriteStderr(text++[10]))).
Definition abortLinear:=SetEnv(lit("LEAN_ABORT_ON_NONLINEAR"%string))(lit("1"%string)).
Definition abortPanic:=SetEnv(lit("LEAN_ABORT_ON_PANIC"%string))(lit("1"%string)).
Definition setupHandler error:=bind(eprintln(lit("con-leche: cannot set the runtime's abort variables: "%string)++error))(fun _=>Return false).
Definition setup:=catch(bind(request abortLinear)(fun _=>bind(request abortPanic)(fun _=>Return true)))setupHandler.
Definition internal error:=bind(catch(eprintln(lit("con-leche: internal error: "%string)++error))(fun _=>Return tt))(fun _=>Return 3).
Definition run(body:Program nat):=bind setup(fun ready=>if ready then catch body internal else Return 3).
Definition setupTrace:Trace:=[(abortLinear,inr tt);(abortPanic,inr tt)].
Lemma constant_bind A B(p:Program A)(value:B)trace result:
 Runs(bind p(fun _=>Return value))trace(Normal result)->result=value.
Proof.
 intro Run;destruct(bind_inv A B p(fun _=>Return value)trace(Normal result)Run)as[[v[before[after[Equal[First Last]]]]]|[[e[Bad _]]|[n[Bad _]]]];try discriminate.
 inversion Last;reflexivity.
Qed.
Lemma setup_handler error trace result:Runs(setupHandler error)trace(Normal result)->result=false.
Proof. apply constant_bind. Qed.
Lemma internal_code error trace result:Runs(internal error)trace(Normal result)->result=3.
Proof. apply constant_bind. Qed.
Theorem setup_ready trace:Runs setup trace(Normal true)->trace=setupTrace.
Proof.
 intro Run;destruct(catch_inv bool _ setupHandler trace(Normal true)Run)as[[v[Equal First]]|[[e[before[after[Equal[First Last]]]]]|[n[Bad _]]]];[inversion Equal;subst v|pose proof(setup_handler e after true Last);discriminate|discriminate].
 destruct(request_bind_inv bool abortLinear _ trace(Normal true)First)as[[rest[Prefix Next]]|[e[_ Bad]]];[|discriminate].
 destruct(request_bind_inv bool abortPanic _ rest(Normal true)Next)as[[last[Suffix Done]]|[e[_ Bad]]];[|discriminate].
 inversion Done;subst;reflexivity.
Qed.
Theorem setup_succeeds:Runs setup setupTrace(Normal true).
Proof. apply catch_normal;unfold setupTrace;repeat constructor. Qed.
Theorem normal_body body trace code:code<>3->Runs(run body)trace(Normal code)->
 exists bodyTrace,trace=setupTrace++bodyTrace /\ Runs body bodyTrace(Normal code).
Proof.
 intros Different Run;destruct(bind_inv bool nat setup _ trace(Normal code)Run)as[[ready[before[after[Equal[First Last]]]]]|[[e[Bad _]]|[n[Bad _]]]];try discriminate.
 destruct ready;[|inversion Last;subst;contradiction].
 pose proof(setup_ready before First)as Prefix;subst before.
 destruct(catch_inv nat body internal after(Normal code)Last)as[[v[Same Body]]|[[e[t1[t2[Same[Body Handler]]]]]|[n[Bad _]]]].
 - inversion Same;subst v;exists after;split;assumption.
 - pose proof(internal_code e t2 code Handler);contradiction.
 - discriminate.
Qed.
Theorem body_return body trace code:Runs body trace(Normal code)->Runs(run body)(setupTrace++trace)(Normal code).
Proof. intro Run;apply(bind_normal bool nat setup _ setupTrace true trace(Normal code));[exact setup_succeeds|apply catch_normal;exact Run]. Qed.
Theorem setup_diagnostic_failure error failure:
 Runs(run(Return 0))
 [(abortLinear,inl error);(GetStderr,inr tt);
  (WriteStderr(lit("con-leche: cannot set the runtime's abort variables: "%string)++error++[10]),inl failure)]
 (Fault failure).
Proof.
 unfold run;apply bind_fault;unfold setup,setupHandler,eprintln.
 cbn[request bind catch];repeat constructor.
Qed.
Theorem body_diagnostic_failure error failure:
 Runs(run(Raise error))
 (setupTrace++[(GetStderr,inr tt);
  (WriteStderr(lit("con-leche: internal error: "%string)++error++[10]),inl failure)])(Normal 3).
Proof.
 unfold run;apply(bind_normal bool nat setup _ setupTrace true _ (Normal 3));[exact setup_succeeds|].
 cbn[catch];unfold internal,eprintln;cbn[request bind catch];repeat constructor.
Qed.
End SourceProcessRun.
Print Assumptions SourceProcessRun.normal_body.
Print Assumptions SourceProcessRun.setup_diagnostic_failure.
Print Assumptions SourceProcessRun.body_diagnostic_failure.
