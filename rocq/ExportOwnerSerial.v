(** Exact serialRest normal-return control, including immediate serialChunks
    errors and the subsequent serialLoop. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportStreamEquiv ExportSerialChunks ExportSerialTrace
 ExportRoundsGlobal ExportRoundsFallbackState ExportOwnerFallback.
Import ListNotations ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportOwnerSerial.
Inductive Runs width g buffers:ExportLocated.Result(list Declaration)->Prop:=
 |failed:forall err,ExportSerialChunks.run width(ExportOwnerFallback.state g)[](lineNo g)(total g)buffers=inl err->Runs width g buffers(inl err)
 |rest:forall next tail m u reads result,
   ExportSerialChunks.run width(ExportOwnerFallback.state g)[](lineNo g)(total g)buffers=inr(next,tail,m,u)->
   ExportSerialTrace.Runs width next tail m u reads result->Runs width g buffers(ExportStreamEquiv.observe result).
Theorem outcome width g buffers result:GOK width g->Runs width g buffers result->
 exists chunks,ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width chunks)=result.
Proof.
 intros Global Run;inversion Run;subst.
 - destruct(ExportOwnerFallback.serial_error width(ExportOwnerFallback.state g)[](lineNo g)(total g)buffers err
     (ExportRoundsFallbackState.reached width g Global)H)as[prefix Parsed];exists(prefix++buffers);exact Parsed.
 - destruct(ExportOwnerFallback.serial_rest width(ExportOwnerFallback.state g)[](lineNo g)(total g)buffers next tail m u reads result0
     (ExportRoundsFallbackState.reached width g Global)H H0)as[prefix Parsed].
   exists(prefix++(buffers++ExportSerialTrace.input reads));exact Parsed.
Qed.
End ExportOwnerSerial.
Print Assumptions ExportOwnerSerial.outcome.
