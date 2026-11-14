(** The source Reached invariant for actual guarded chunks. Its witnesses
    retain the exact read chunks and the serial driver's error precedence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver.
Import ListNotations.
Unset Implicit Arguments.
Module ExportStreamReached.
Definition Reached width st carry number total:Prop:=exists done,forall rest,
 ExportFastDriver.parseChunksAt width(done++rest)=ExportFastDriver.chunks width st carry number total rest.
Theorem initial width:Reached width StateD_init[]0 0.
Proof. exists[];intro;reflexivity. Qed.
Theorem step width st carry number total buffer next tail lineNo sum:
 Reached width st carry number total->
 ExportFastDriver.chunkStep width st carry number total buffer=inr(next,tail,lineNo,sum)->
 Reached width next tail lineNo sum.
Proof.
 intros[done Done]Step;exists(done++[buffer]);intro rest.
 rewrite <- app_assoc;cbn[app];rewrite Done;cbn[ExportFastDriver.chunks];rewrite Step;reflexivity.
Qed.
Theorem error width st carry number total buffer reason:
 Reached width st carry number total->
 ExportFastDriver.chunkStep width st carry number total buffer=inl reason->
 exists reads,ExportFastDriver.parseChunksAt width reads=inl reason.
Proof.
 intros[done Done]Step;exists(done++[buffer]);rewrite Done;cbn[ExportFastDriver.chunks];rewrite Step;reflexivity.
Qed.
Theorem finish width st carry number total:Reached width st carry number total->
 exists reads,ExportFastDriver.parseChunksAt width reads=ExportFastDriver.chunkFinish width st carry number.
Proof. intros[done Done];exists done;specialize(Done[]);rewrite app_nil_r in Done;exact Done. Qed.
End ExportStreamReached.
Print Assumptions ExportStreamReached.step.
Print Assumptions ExportStreamReached.finish.
