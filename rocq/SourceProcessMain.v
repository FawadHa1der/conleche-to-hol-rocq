(** Exact source main wrapper: BaseIO drain creation, run, stdout flush,
    stderr flush, best-effort drain, then UInt8 process exit. Flush errors
    propagate because these flushes are outside Main.run's catch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceProcessEffects SourceProcessTraceFacts SourceProcessRun.
Import ListNotations SourceProcessEffects SourceProcessTraceFacts.
Unset Implicit Arguments.
Module SourceProcessMain.
Definition drain:=catch(bind(request ReadDrain)(fun _=>request CallDrain))(fun _=>Return tt).
Definition finish(code:nat):Program nat:=bind(request GetStdout)(fun _=>
 bind(request FlushStdout)(fun _=>bind(request GetStderr)(fun _=>
 bind(request FlushStderr)(fun _=>bind drain(fun _=>Exit(code mod 256)))))).
Definition main(body:Program nat):=bind(request MakeDrain)(fun _=>bind(SourceProcessRun.run body)finish).
Definition flushTrace:Trace:=[(GetStdout,inr tt);(FlushStdout,inr tt);(GetStderr,inr tt);(FlushStderr,inr tt)].
Theorem drain_reply reply:Runs drain[(ReadDrain,inr tt);(CallDrain,reply)](Normal tt).
Proof. destruct reply as[error|[]];unfold drain;cbn[request bind catch];repeat constructor. Qed.
Theorem drain_trace trace out:Runs drain trace out->out=Normal tt /\
 exists reply,trace=[(ReadDrain,inr tt);(CallDrain,reply)].
Proof.
 intro Run;unfold drain in Run;cbn[request bind catch]in Run;inversion Run;subst;destruct reply as[error|[]].
 - cbn[GoodReply fallible]in *;discriminate.
 - cbn[catch bind request]in *.
   match goal with H:Runs(Call CallDrain _) _ _|-_=>inversion H;subst end.
   destruct reply as[error|[]];cbn[catch]in *;
   match goal with H:Runs(Return _) _ _|-_=>inversion H;subst end;
   split;[reflexivity|eexists;reflexivity|reflexivity|eexists;reflexivity].
Qed.
Theorem finish_exit code trace status:Runs(finish code)trace(Halted status)->
 status=code mod 256 /\ exists reply,
 trace=flushTrace++[(ReadDrain,inr tt);(CallDrain,reply)].
Proof.
 intro Run;destruct(base_request_bind_inv nat GetStdout _ trace(Halted status)eq_refl Run)as[t1[E1 R1]].
 destruct(request_bind_inv nat FlushStdout _ t1(Halted status)R1)as[[t2[E2 R2]]|[e[_ Bad]]];[|discriminate].
 destruct(base_request_bind_inv nat GetStderr _ t2(Halted status)eq_refl R2)as[t3[E3 R3]].
 destruct(request_bind_inv nat FlushStderr _ t3(Halted status)R3)as[[t4[E4 R4]]|[e[_ Bad]]];[|discriminate].
 destruct(bind_inv unit nat drain _ t4(Halted status)R4)as[[v[before[after[Equal[First Last]]]]]|[[e[Bad First]]|[n[Bad First]]]].
 - destruct(drain_trace before(Normal v)First)as[_[reply Prefix]].
   inversion Last;subst;split;[reflexivity|exists reply;cbn[flushTrace];reflexivity].
 - destruct(drain_trace t4(Fault e)First)as[Impossible _];discriminate.
 - destruct(drain_trace t4(Halted n)First)as[Impossible _];discriminate.
Qed.
Theorem finish_run code reply:Runs(finish code)
 (flushTrace++[(ReadDrain,inr tt);(CallDrain,reply)])(Halted(code mod 256)).
Proof.
 unfold finish,flushTrace;cbn[request bind];do 4(apply Replied;[exact I|]).
 change(Runs(bind drain(fun _=>@Exit nat(code mod 256)))
 ([(ReadDrain,inr tt);(CallDrain,reply)]++[])(Halted(code mod 256))).
 apply(bind_normal unit nat drain _ _ tt [] _);[apply drain_reply|constructor].
Qed.
Theorem stdout_flush_failure code error:
 Runs(finish code)[(GetStdout,inr tt);(FlushStdout,inl error)](Fault error).
Proof. unfold finish;cbn[request bind];repeat constructor. Qed.
Theorem stderr_flush_failure code error:
 Runs(finish code)[(GetStdout,inr tt);(FlushStdout,inr tt);(GetStderr,inr tt);(FlushStderr,inl error)](Fault error).
Proof. unfold finish;cbn[request bind];repeat constructor. Qed.
Theorem run_exit body trace code reply:Runs(SourceProcessRun.run body)trace(Normal code)->
 Runs(main body)((MakeDrain,inr tt)::(trace++flushTrace++[(ReadDrain,inr tt);(CallDrain,reply)]))(Halted(code mod 256)).
Proof.
 intro Run;unfold main;cbn[request bind];constructor;[exact I|].
 change(Runs(bind(SourceProcessRun.run body)finish)(trace++flushTrace++[(ReadDrain,inr tt);(CallDrain,reply)])(Halted(code mod 256))).
 eapply bind_normal;[exact Run|apply finish_run].
Qed.
End SourceProcessMain.
Print Assumptions SourceProcessMain.finish_exit.
Print Assumptions SourceProcessMain.stdout_flush_failure.
Print Assumptions SourceProcessMain.run_exit.
