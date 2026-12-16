(** Source main for typed IO bodies.  Flushes remain outside run's catch;
    drain is best-effort and the final UInt8 exit is terminal. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceProcessEffects SourceProcessMain SourceIOEffects SourceIOTraceFacts
 SourceIOControl SourceIORun.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceIOMain.
Definition finish code:=embed(SourceProcessMain.finish code).
Definition main(body:Program nat):=Call(UnitOp SourceProcessEffects.MakeDrain)(fun reply=>match reply with
 |inl error=>Raise error|inr _=>bind(SourceIORun.run body)finish end).
Definition suffix reply:=map embedEvent(SourceProcessMain.flushTrace++[(SourceProcessEffects.ReadDrain,inr tt);(SourceProcessEffects.CallDrain,reply)]).
Definition trace bodyTrace reply:=Response(UnitOp SourceProcessEffects.MakeDrain)(inr tt)::(SourceIORun.setupTrace++bodyTrace++suffix reply).
Theorem run_exit body before code reply:Runs(SourceIORun.run body)before(Normal code)->
 Runs(main body)(Response(UnitOp SourceProcessEffects.MakeDrain)(inr tt)::(before++suffix reply))(Halted(code mod 256)).
Proof.
 intro Run;constructor;[exact I|].
 eapply bind_normal;[exact Run|apply embed_runs;apply SourceProcessMain.finish_run].
Qed.
Theorem body_exit body events code reply:Runs body events(Normal code)->
 Runs(main body)(trace events reply)(Halted(code mod 256)).
Proof.
 intro Run;unfold trace;rewrite app_assoc.
 apply run_exit;apply SourceIORun.body_return;exact Run.
Qed.
Theorem accepted body events:NoExit body->
 (forall t c,Runs body t(Normal c)->c<256)->
 Runs(main body)events(Halted 0)->
 exists bodyTrace reply,Runs body bodyTrace(Normal 0) /\ events=trace bodyTrace reply.
Proof.
 intros Good Bounded Run;destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Reply Next]]]].
 destruct reply as[error|[]];[discriminate Reply|].
 destruct(bind_inv _ _ _ _ _ _ Next)as[[code[before[after[Rest[Earlier Finished]]]]]|[[error[Bad _]]|[code[Equal Exited]]]].
 - destruct(embed_inv _ _ _ _ Finished)as[old[After Old]].
   destruct(SourceProcessMain.finish_exit code old 0 Old)as[Status[drainReply Suffix]].
   assert(Different:code<>3)by(intro E;subst code;cbn in Status;discriminate).
   destruct(SourceIORun.normal_body body before code Different Earlier)as[bodyTrace[Before Body]].
   pose proof(Bounded bodyTrace code Body)as Bound.
   rewrite Nat.mod_small in Status by exact Bound;subst code.
   exists bodyTrace,drainReply;split;[exact Body|].
   rewrite Events,Rest,Before,After,Suffix;unfold trace,suffix;rewrite app_assoc;reflexivity.
 - discriminate.
 - exfalso;exact(no_exit _ _ _ _ (SourceIORun.run_no_exit body Good)Exited).
Qed.
End SourceIOMain.
Print Assumptions SourceIOMain.body_exit.
Print Assumptions SourceIOMain.accepted.
