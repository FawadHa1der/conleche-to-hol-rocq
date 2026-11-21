(** Whole actual dec_chunk invocation: real local initialization, checked
    byte-loop execution and return determine both value and decimal power. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontNatLiteralArithmeticCode AguaLFrontDecChunkModel.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontNatLiteralArithmeticCode AguaLFrontDecChunkModel.
Unset Implicit Arguments.
Module AguaLFrontDecChunkInvoke.
Theorem dec_chunk_invoke p name fuel s start length returned final:
 lookup p name=Some exactDecChunk->invoke p(exec p fuel)name[start;length]s=Ok(returned,final)->
 final=s /\exists value power,returned=[value;power] /\decChunkModel fuel(heap s)start length(W 0)(W 0)(W 1)=Some(value,power).
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactDecChunk)in Run;[|exact Lookup].
 destruct Run as(signal & last & Body & Values & Final);destruct fuel as[|fuel];[discriminate|].
 cbn[exactDecChunk body exec step evalE bind]in Body.
 destruct(step p(exec p fuel)decChunkLoop(setLoc(State(heap s)(localsInit[start;length]))3(W 1)))as[[loopSignal middle]|error]eqn:Loop;
 cbn[bind]in Body;[|discriminate].
 destruct(dec_chunk_loop p(Datatypes.S fuel)(setLoc(State(heap s)(localsInit[start;length]))3(W 1))loopSignal middle Loop)
 as(Normal & Memory & Start & Length & Model).
 subst loopSignal;cbn[step evalArgs evalE bind]in Body;injection Body as Signal Last;subst signal last.
 cbn[retVal]in Values;split.
 - subst final;cbn[heap]in Memory;rewrite Memory;destruct s;reflexivity.
 - exists(locals middle 2),(locals middle 3);split;[exact Values|exact Model].
Qed.
End AguaLFrontDecChunkInvoke.
Print Assumptions AguaLFrontDecChunkInvoke.dec_chunk_invoke.
