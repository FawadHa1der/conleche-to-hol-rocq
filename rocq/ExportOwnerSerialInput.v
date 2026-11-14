(** Serial fallback traces indexed by all already-read buffers and subsequent
    serial read chunks. Earlier errors retain their source precedence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportStreamEquiv ExportSerialChunks ExportSerialTrace
 ExportRoundsGlobal ExportOwnerFallback ExportOwnerSerial ExportOwnerProvenance.
Import ListNotations ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportOwnerSerialInput.
Inductive Runs width g buffers:list(list nat)->ExportLocated.Result(list Declaration)->Prop:=
 |failed:forall err,ExportSerialChunks.run width(ExportOwnerFallback.state g)[](lineNo g)(total g)buffers=inl err->Runs width g buffers buffers(inl err)
 |rest:forall next tail m u reads result,
   ExportSerialChunks.run width(ExportOwnerFallback.state g)[](lineNo g)(total g)buffers=inr(next,tail,m,u)->
   ExportSerialTrace.Runs width next tail m u reads result->
   Runs width g buffers(buffers++ExportSerialTrace.input reads)(ExportStreamEquiv.observe result).
Theorem forget width g buffers input result:Runs width g buffers input result->ExportOwnerSerial.Runs width g buffers result.
Proof. intro Run;destruct Run;[apply ExportOwnerSerial.failed|eapply ExportOwnerSerial.rest];eassumption. Qed.
Theorem exact_input width prefix g buffers input result:ExportOwnerProvenance.Reached width prefix g->Runs width g buffers input result->
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(prefix++input))=result.
Proof.
 intros Prefix Run;destruct Run.
 - rewrite Prefix,<-(app_nil_r buffers),ExportSerialChunks.continuation,H;reflexivity.
 - rewrite Prefix,(ExportSerialChunks.serial_rest width(ExportOwnerFallback.state g)[](lineNo g)(total g)buffers next tail m u reads result H H0);reflexivity.
Qed.
End ExportOwnerSerialInput.
Print Assumptions ExportOwnerSerialInput.exact_input.
