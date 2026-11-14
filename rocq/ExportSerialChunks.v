(** The actual owner driver's serialChunks and fallback byte order. Completed
    prefixes compose with subsequent serial reads using the source Reached invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver ExportStreamReached ExportSerialTrace.
Import ListNotations.
Unset Implicit Arguments.
Module ExportSerialChunks.
Fixpoint run width st carry number total buffers:ExportLocated.Result(StateD*list nat*nat*nat):=
 match buffers with
 |[]=>inr(st,carry,number,total)
 |buffer::rest=>match ExportFastDriver.chunkStep width st carry number total buffer with
   |inl reason=>inl reason|inr(next,tail,lineNo,sum)=>run width next tail lineNo sum rest end end.
Definition fallback(buffers:list(list nat))(pending:list nat):=match pending with[]=>buffers|_=>buffers++[pending]end.
Theorem continuation buffers:forall width st carry number total rest,
 ExportFastDriver.chunks width st carry number total(buffers++rest)=
 match run width st carry number total buffers with
 |inl reason=>inl reason|inr(next,tail,lineNo,sum)=>ExportFastDriver.chunks width next tail lineNo sum rest end.
Proof.
 induction buffers as[|buffer buffers IH];intros width st carry number total rest;cbn[run app ExportFastDriver.chunks];[reflexivity|].
 destruct(ExportFastDriver.chunkStep width st carry number total buffer)as[reason|[[[next tail]lineNo]sum]];[reflexivity|apply IH].
Qed.
Theorem reached width st carry number total buffers next tail lineNo sum:
 ExportStreamReached.Reached width st carry number total->run width st carry number total buffers=inr(next,tail,lineNo,sum)->
 ExportStreamReached.Reached width next tail lineNo sum.
Proof.
 intros[done Done]Run;exists(done++buffers);intro rest;rewrite <- app_assoc,Done,continuation,Run;reflexivity.
Qed.
Theorem error width st carry number total buffers reason:
 ExportStreamReached.Reached width st carry number total->run width st carry number total buffers=inl reason->
 exists input,ExportFastDriver.parseChunksAt width input=inl reason.
Proof.
 intros[done Done]Run;exists(done++buffers);rewrite Done.
 rewrite <-(app_nil_r buffers),continuation,Run;reflexivity.
Qed.
Theorem serial_rest width st carry number total buffers next tail lineNo sum reads result:
 run width st carry number total buffers=inr(next,tail,lineNo,sum)->
 ExportSerialTrace.Runs width next tail lineNo sum reads result->
 ExportFastDriver.chunks width st carry number total(buffers++ExportSerialTrace.input reads)=result.
Proof. intros Run Reads;rewrite continuation,Run;apply ExportSerialTrace.exact_chunks;assumption. Qed.
Lemma concat_append lhs rhs:concatBytes(lhs++rhs)=concatBytes lhs++concatBytes rhs.
Proof. induction lhs;cbn[concatBytes app];[reflexivity|rewrite IHlhs,app_assoc;reflexivity]. Qed.
Theorem fallback_bytes buffers pending:concatBytes(fallback buffers pending)=concatBytes buffers++pending.
Proof.
 destruct pending as[|b pending];unfold fallback;[rewrite app_nil_r;reflexivity|].
 rewrite concat_append;cbn[concatBytes];rewrite app_nil_r;reflexivity.
Qed.
End ExportSerialChunks.
Print Assumptions ExportSerialChunks.continuation.
Print Assumptions ExportSerialChunks.serial_rest.
