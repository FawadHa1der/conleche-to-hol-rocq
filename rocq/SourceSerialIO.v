(** The actual forward-only read loop, including read/open exceptions.
    Empty reads are EOF, not input chunks.  Normal-return traces identify
    exactly the Fast parser execution; no second parse supplies a verdict. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver ExportSerialTrace SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceSerialIO.
Local Opaque ExportFastDriver.chunkStep ExportFastDriver.chunkFinish.
CoFixpoint loop width handle chunk st carry number total:Program(ExportLocated.Result StateD):=
 Call(Read handle chunk)(fun reply=>match reply with
 |inl error=>Raise error
 |inr bytes=>match bytes with
   |[]=>Return(ExportFastDriver.chunkFinish width st carry number)
   |_=>match ExportFastDriver.chunkStep width st carry number total bytes with
     |inl reason=>Return(inl reason)
     |inr(next,tail,lineNo,sum)=>loop width handle chunk next tail lineNo sum end end end).
Definition handle width h chunk:=loop width h chunk StateD_init[]0 0.
Definition file width path chunk:=Call(OpenRead path)(fun reply=>match reply with
 |inl error=>Raise error|inr h=>handle width h chunk end).
Lemma loop_unfold width h chunk st carry number total:
 loop width h chunk st carry number total=Call(Read h chunk)(fun reply=>match reply with
 |inl error=>Raise error
 |inr bytes=>match bytes with
   |[]=>Return(ExportFastDriver.chunkFinish width st carry number)
   |_=>match ExportFastDriver.chunkStep width st carry number total bytes with
     |inl reason=>Return(inl reason)
     |inr(next,tail,lineNo,sum)=>loop width h chunk next tail lineNo sum end end end).
Proof. rewrite <-(observe_eq _ (loop _ _ _ _ _ _ _));reflexivity. Qed.
Definition trace h chunk reads:=map(fun bytes=>Response(Read h chunk)(inr bytes))reads.
Theorem serial_runs width h chunk st carry number total reads result:
 Forall(fun bytes=>length bytes<=chunk /\ Forall(fun b=>b<256)bytes)reads->
 ExportSerialTrace.Runs width st carry number total reads result->
 Runs(loop width h chunk st carry number total)(trace h chunk reads)(Normal result).
Proof.
 intros Bounded Run;revert Bounded;induction Run;intro Bounded;
 inversion Bounded;subst;rewrite loop_unfold;unfold trace in *;cbn[map];constructor;try assumption.
 - constructor.
 - rewrite H;constructor.
 - rewrite H;apply IHRun;assumption.
Qed.
Theorem file_runs width path h chunk reads result:
 Forall(fun bytes=>length bytes<=chunk /\ Forall(fun b=>b<256)bytes)reads->
 ExportSerialTrace.Runs width StateD_init[]0 0 reads result->
 Runs(file width path chunk)(Response(OpenRead path)(inr h)::trace h chunk reads)(Normal result).
Proof. intros Bounded Run;unfold file,handle;constructor;[exact I|apply serial_runs;assumption]. Qed.
Theorem read_fault width h chunk st carry number total error:
 Runs(loop width h chunk st carry number total)[Response(Read h chunk)(inl error)](Fault error).
Proof. rewrite loop_unfold;constructor;[reflexivity|constructor]. Qed.
Theorem open_fault width path chunk error:
 Runs(file width path chunk)[Response(OpenRead path)(inl error)](Fault error).
Proof. constructor;[reflexivity|constructor]. Qed.
Theorem loop_normal width h chunk st carry number total events result:
 Runs(loop width h chunk st carry number total)events(Normal result)->
 exists reads,events=trace h chunk reads /\
 Forall(fun bytes=>length bytes<=chunk /\ Forall(fun b=>b<256)bytes)reads /\
 ExportSerialTrace.Runs width st carry number total reads result.
Proof.
 revert st carry number total result;induction events as[|event events IH];
 intros st carry number total result Run;rewrite loop_unfold in Run;
 destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Good Next]]]];[discriminate|].
 inversion Events;subst event rest;clear Events Run.
 destruct reply as[error|bytes];[inversion Next|].
 destruct bytes as[|byte buffer].
 - inversion Next;subst;exists[[]];split;[reflexivity|split;[constructor;[exact Good|constructor]|constructor]].
 - destruct(ExportFastDriver.chunkStep width st carry number total(byte::buffer))
     as[reason|[[[next tail]lineNo]sum]]eqn:Step.
   + inversion Next;subst;exists[byte::buffer];split;[reflexivity|split;[constructor;[exact Good|constructor]|constructor;exact Step]].
   + destruct(IH next tail lineNo sum result Next)as[reads[Events[Bounded Parsed]]].
     exists((byte::buffer)::reads);split;[cbn[trace map];rewrite Events;reflexivity|].
     split;[constructor;assumption|econstructor;eassumption].
Qed.
Theorem file_normal width path chunk events result:
 Runs(file width path chunk)events(Normal result)->
 exists h reads,events=Response(OpenRead path)(inr h)::trace h chunk reads /\
 Forall(fun bytes=>length bytes<=chunk /\ Forall(fun b=>b<256)bytes)reads /\
 ExportFastDriver.parseChunksAt width(ExportSerialTrace.input reads)=result.
Proof.
 intro Run;destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Good Next]]]].
 destruct reply as[error|h];[inversion Next|].
 destruct(loop_normal width h chunk StateD_init[]0 0 rest result Next)as[reads[Rest[Bounded Parsed]]].
 exists h,reads;split;[rewrite Events,Rest;reflexivity|split;[exact Bounded|]].
 apply ExportSerialTrace.initial_result;exact Parsed.
Qed.
End SourceSerialIO.
Print Assumptions SourceSerialIO.serial_runs.
Print Assumptions SourceSerialIO.file_runs.
Print Assumptions SourceSerialIO.file_normal.
