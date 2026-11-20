(** Every rich pool value transition projects to the already audited
    check-pool transition. The rich row still carries its original message;
    this projection is not used to reconstruct erased messages. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax CachedExecutable CachedPoolInterleaving CachedPoolResults
 SourceDiagnosticCore SourceDiagnosticFailure SourceDiagnosticPoolResults SourceDiagnosticPoolInterleaving.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolProjection.
Module E:=SourceDiagnosticPoolInterleaving.
Module Old:=CachedPoolInterleaving.
Module F:=SourceDiagnosticFailure.
Section Related.
Variables(mode:CheckMode)(core:SourceIndex.SourceIndex.Indexed->SourceDiagnosticCore.CoreFns).
Hypothesis related:forall fe,SourceDiagnosticCore.Related(core fe)(CachedExecutable.core mode fe).
Theorem tick fe pcs w s:
 option_map E.erase(E.tick core fe pcs w s)=Old.tick mode fe pcs w(E.erase s).
Proof.
 unfold E.tick,Old.tick;cbn[E.erase Old.workers];rewrite nth_error_map.
 destruct(nth_error(E.workers s)w)as[[fuel phase claims rows]|]eqn:At;[|reflexivity].
 destruct phase;cbn[option_map E.phase E.remaining E.claims E.rows E.eraseWorker E.erasePhase
   Old.phase Old.remaining Old.claims Old.rows Old.cursor Old.limit].
 - destruct fuel.
   + cbn[option_map];rewrite E.erase_update;reflexivity.
   + destruct(nth_error pcs(E.cursor s))eqn:Found;cbn[option_map];unfold E.erase;
     cbn[E.cursor E.limit E.workers Old.cursor Old.limit];rewrite Found,CachedPoolResults.set_map;reflexivity.
 - cbn[option_map];rewrite E.erase_update;reflexivity.
 - destruct(nth_error pcs k)as[pc|];[|reflexivity].
   destruct(k<?observed);cbn[option_map];rewrite E.erase_update;[|reflexivity].
   unfold E.eraseWorker;cbn[E.remaining E.phase E.claims E.rows E.erasePhase].
   rewrite(SourceDiagnosticPoolResults.worker_erasure mode core fe k pc related);reflexivity.
 - cbn[option_map];unfold E.erase;cbn[E.cursor E.limit E.workers].
   rewrite CachedPoolResults.set_map,E.lowered_erasure;reflexivity.
 - cbn[option_map];rewrite E.erase_update.
   unfold E.eraseWorker;cbn[E.remaining E.phase E.claims E.rows E.erasePhase].
   unfold E.eraseRows;rewrite map_app;reflexivity.
 - reflexivity.
Qed.
Theorem runs fe pcs s out:E.Runs core fe pcs s out->Old.Runs mode fe pcs(E.erase s)(E.erase out).
Proof.
 intro Run;induction Run;[constructor|].
 eapply Old.step;[rewrite <-(tick fe pcs w s),H;reflexivity|exact IHRun].
Qed.
End Related.
End SourceDiagnosticPoolProjection.
Print Assumptions SourceDiagnosticPoolProjection.runs.
