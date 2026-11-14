(** Finite normal-return read traces of source Stream.serialLoop. A read of
    an empty buffer is EOF and is not fed to chunkStep. Runtime read exceptions
    and nontermination are outside this normal-return relation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver ExportStreamReached.
Import ListNotations.
Unset Implicit Arguments.
Module ExportSerialTrace.
Fixpoint input(reads:list(list nat)):=match reads with
 |[]=>[]|buffer::rest=>match buffer with []=>[]|_=>buffer::input rest end end.
Inductive Runs(width:nat):StateD->list nat->nat->nat->list(list nat)->ExportLocated.Result StateD->Prop:=
 |eof:forall st carry number total,
   Runs width st carry number total[[]](ExportFastDriver.chunkFinish width st carry number)
 |error:forall st carry number total byte buffer reason,
   ExportFastDriver.chunkStep width st carry number total(byte::buffer)=inl reason->
   Runs width st carry number total[byte::buffer](inl reason)
 |next:forall st carry number total byte buffer nextSt tail lineNo sum rest result,
   ExportFastDriver.chunkStep width st carry number total(byte::buffer)=inr(nextSt,tail,lineNo,sum)->
   Runs width nextSt tail lineNo sum rest result->
   Runs width st carry number total((byte::buffer)::rest)result.
Theorem exact_chunks width st carry number total reads result:
 Runs width st carry number total reads result->
 ExportFastDriver.chunks width st carry number total(input reads)=result.
Proof.
 intro Run;induction Run;cbn[input ExportFastDriver.chunks];[reflexivity|rewrite H;reflexivity|rewrite H;exact IHRun].
Qed.
Theorem reached_result width st carry number total reads result:
 ExportStreamReached.Reached width st carry number total->Runs width st carry number total reads result->
 exists prefix,ExportFastDriver.parseChunksAt width(prefix++input reads)=result.
Proof. intros[prefix Prefix]Run;exists prefix;rewrite Prefix;apply exact_chunks;assumption. Qed.
Theorem initial_result width reads result:Runs width StateD_init[]0 0 reads result->
 ExportFastDriver.parseChunksAt width(input reads)=result.
Proof. apply exact_chunks. Qed.
Theorem input_bounded reads:Forall(fun c=>c<256)(concatBytes reads)->
 Forall(fun c=>c<256)(concatBytes(input reads)).
Proof.
 induction reads as[|[|b buffer]rest IH];cbn[input concatBytes];intro Bytes;try solve[constructor].
 apply Forall_app in Bytes as[Buffer Rest];apply Forall_app;split;[exact Buffer|apply IH;exact Rest].
Qed.
End ExportSerialTrace.
Print Assumptions ExportSerialTrace.exact_chunks.
Print Assumptions ExportSerialTrace.initial_result.
