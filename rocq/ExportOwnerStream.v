(** streamLoop value-control traces. Read tasks supply windows and owner tasks
    supply guarded replies. These finite normal-return traces do not model
    native scheduling, promise exceptions or compiler execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportStreamEquiv ExportSerialChunks
 ExportRoundsGlobal ExportOwnerBegin ExportOwnerCommit ExportOwnerSerial.
Import ListNotations ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportOwnerStream.
Inductive Runs defaults width:GSt->list(list nat)->ExportLocated.Result(list Declaration)->Prop:=
 |done:forall g,Runs defaults width g[](inr(declarations g))
 |empty_rest:forall g nbs pending result,ExportSerialChunks.fallback nbs pending<>[]->
   ExportOwnerSerial.Runs width g(ExportSerialChunks.fallback nbs pending)result->Runs defaults width g[]result
 |begin_fallback:forall g bs nbs pending result,bs<>[]->
   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs None->
   ExportOwnerSerial.Runs width g(ExportSerialChunks.fallback(bs++nbs)pending)result->Runs defaults width g bs result
 |finish_fallback:forall g bs vs W nr replies nbs nbs' pending' result,bs<>[]->
   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->
   ExportOwnerCommit.run defaults width g bs vs W replies=None->
   ExportOwnerSerial.Runs width g(ExportSerialChunks.fallback((bs++nbs)++nbs')pending')result->Runs defaults width g bs result
 |advance:forall g bs vs W nr replies next nbs result,bs<>[]->
   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->
   ExportOwnerCommit.run defaults width g bs vs W replies=Some next->
   Runs defaults width next nbs result->Runs defaults width g bs result.
Theorem outcome defaults width g bs result:Runs defaults width g bs result->GOK width g->
 exists chunks,ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width chunks)=result.
Proof.
 intro Run;induction Run;intro Global.
 - destruct(ExportRoundsGlobal.finish width g Global)as[chunks[st[Parsed Decls]]].
   exists chunks;rewrite Parsed;cbn[ExportStreamEquiv.observe];rewrite Decls;reflexivity.
 - eapply ExportOwnerSerial.outcome; eassumption.
 - eapply ExportOwnerSerial.outcome; eassumption.
 - eapply ExportOwnerSerial.outcome; eassumption.
 - apply IHRun;eapply ExportOwnerCommit.successful; eassumption.
Qed.
Theorem initial defaults width bs result:Runs defaults width initial bs result->
 exists chunks,ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width chunks)=result.
Proof. intro Run;apply outcome with(defaults:=defaults)(g:=initial)(bs:=bs);[exact Run|apply ExportRoundsGlobal.init]. Qed.
End ExportOwnerStream.
Print Assumptions ExportOwnerStream.initial.
