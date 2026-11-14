(** The same finite coordinator branch traces, now retaining the precise
    window/fallback input chunks. Native read-task provenance is separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportStreamEquiv ExportSerialChunks
 ExportRoundsGlobal ExportOwnerBegin ExportOwnerCommit ExportOwnerSerialInput ExportOwnerStream ExportOwnerProvenance.
Import ListNotations ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportOwnerStreamInput.
Inductive Runs defaults width:GSt->list(list nat)->list(list nat)->ExportLocated.Result(list Declaration)->Prop:=
 |done:forall g,Runs defaults width g[][](inr(declarations g))
 |empty_rest:forall g nbs pending input result,ExportSerialChunks.fallback nbs pending<>[]->
   ExportOwnerSerialInput.Runs width g(ExportSerialChunks.fallback nbs pending)input result->Runs defaults width g[]input result
 |begin_fallback:forall g bs nbs pending input result,bs<>[]->
   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs None->
   ExportOwnerSerialInput.Runs width g(ExportSerialChunks.fallback(bs++nbs)pending)input result->Runs defaults width g bs input result
 |finish_fallback:forall g bs vs W nr replies nbs nbs' pending' input result,bs<>[]->
   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->
   ExportOwnerCommit.run defaults width g bs vs W replies=None->
   ExportOwnerSerialInput.Runs width g(ExportSerialChunks.fallback((bs++nbs)++nbs')pending')input result->Runs defaults width g bs input result
 |advance:forall g bs vs W nr replies next nbs input result,bs<>[]->
   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->
   ExportOwnerCommit.run defaults width g bs vs W replies=Some next->
   Runs defaults width next nbs input result->Runs defaults width g bs(bs++input)result.
Theorem forget defaults width g bs input result:Runs defaults width g bs input result->ExportOwnerStream.Runs defaults width g bs result.
Proof.
 intro Run;induction Run.
 - apply ExportOwnerStream.done.
 - eapply ExportOwnerStream.empty_rest;[exact H|eapply ExportOwnerSerialInput.forget;exact H0].
 - eapply ExportOwnerStream.begin_fallback;[exact H|exact H0|eapply ExportOwnerSerialInput.forget;exact H1].
 - eapply ExportOwnerStream.finish_fallback;[exact H|exact H0|exact H1|eapply ExportOwnerSerialInput.forget;exact H2].
 - eapply ExportOwnerStream.advance;eassumption.
Qed.
Theorem exact_input defaults width g bs input result:Runs defaults width g bs input result->forall prefix,
 GOK width g->ExportOwnerProvenance.Reached width prefix g->
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(prefix++input))=result.
Proof.
 intro Run;induction Run;intros prefix Global Prefix.
 - rewrite app_nil_r;apply ExportOwnerProvenance.finish;exact Prefix.
 - eapply ExportOwnerSerialInput.exact_input;eassumption.
 - eapply ExportOwnerSerialInput.exact_input;eassumption.
 - eapply ExportOwnerSerialInput.exact_input;eassumption.
 - rewrite app_assoc;apply IHRun.
   + eapply ExportOwnerCommit.successful;eassumption.
   + eapply ExportOwnerProvenance.step;eassumption.
Qed.
Theorem initial defaults width bs input result:Runs defaults width initial bs input result->
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width input)=result.
Proof.
 intro Run;exact(exact_input defaults width initial bs input result Run[](ExportRoundsGlobal.init width)(ExportOwnerProvenance.initial width)).
Qed.
End ExportOwnerStreamInput.
Print Assumptions ExportOwnerStreamInput.initial.
