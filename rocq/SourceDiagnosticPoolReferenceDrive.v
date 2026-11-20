(** A finite rich-diagnostic reference schedule. The already checked erased
    index bounds and decreasing measure are transported through exact
    transitions; rich errors are never reconstructed from the projection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex CachedExecutable SourceDiagnosticCore
 SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceSettled SourceDiagnosticPoolReferenceMacro
 SourceDiagnosticPoolReferenceMacroCorrect SourceDiagnosticPoolReferenceMacroAvailable
 SourceDiagnosticPoolReferenceCollected SourceDiagnosticPoolInterleaving SourceDiagnosticPoolProjection
 SourceDiagnosticPoolCollected CachedPoolInterleaving CachedPoolInterleavingDrive
 CachedPoolInterleavingBounds CachedPoolInterleavingMeasure.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceDrive.
Import SourceDiagnosticPoolReferences.
Module M:=SourceDiagnosticPoolReferenceMacro.
Module S:=SourceDiagnosticPoolReferenceSettled.
Module D:=CachedPoolInterleavingDrive.
Module B:=CachedPoolInterleavingBounds.
Module Old:=CachedPoolInterleaving.
Definition erased s:=P.erase(project s).
Definition Holds mode fe pcs s:=S.Settled s /\ B.Holds mode fe pcs(erased s).
Definition next core fe pcs s:=match D.choose(Old.workers(erased s))with
 |None=>None|Some w=>M.tick core fe pcs w s end.
Definition measure s:=CachedPoolInterleavingMeasure.measure(erased s).
Inductive Runs core fe pcs:State->State->Prop:=
 |refl:forall s,Runs core fe pcs s s
 |step:forall s mid out w,M.tick core fe pcs w s=Some mid->Runs core fe pcs mid out->Runs core fe pcs s out.
Fixpoint drive core fe pcs fuel s:=match fuel with 0=>s|S fuel=>match next core fe pcs s with
 |None=>s|Some out=>drive core fe pcs fuel out end end.
Definition execute core fe pcs count:=drive core fe pcs(measure(initial count(length pcs)))(initial count(length pcs)).
Lemma initial_holds mode fe pcs count:Holds mode fe pcs(initial count(length pcs)).
Proof. split;[apply S.initial|unfold erased;rewrite project_initial,P.erase_initial;apply B.initial_holds]. Qed.
Lemma next_step core fe pcs s out:next core fe pcs s=Some out->exists w,M.tick core fe pcs w s=Some out.
Proof. unfold next;destruct(D.choose(Old.workers(erased s)))as[w|];[intro;exists w;assumption|discriminate]. Qed.
Theorem trace core fe pcs fuel:forall s,Runs core fe pcs s(drive core fe pcs fuel s).
Proof.
 induction fuel;intro s;[constructor|cbn[drive];destruct(next core fe pcs s)as[out|]eqn:Next;[|constructor]].
 destruct(next_step core fe pcs s out Next)as[w Tick];eapply step;[exact Tick|apply IHfuel].
Qed.
Section Related.
Variables(mode:CheckMode)(core:SourceIndex.Indexed->SourceDiagnosticCore.CoreFns).
Hypothesis related:forall view,SourceDiagnosticCore.Related(core view)(CachedExecutable.core mode view).
Lemma erased_tick fe pcs s w out:S.Settled s->M.tick core fe pcs w s=Some out->
 Old.tick mode fe pcs w(erased s)=Some(erased out).
Proof.
 intros Quiet Tick;destruct(SourceDiagnosticPoolReferenceMacroCorrect.tick core fe pcs s w out Quiet Tick)as[_ Fine].
 unfold erased;rewrite <-(SourceDiagnosticPoolProjection.tick mode core related fe pcs w(project s)),Fine;reflexivity.
Qed.
Lemma preserves fe pcs s w out:Holds mode fe pcs s->M.tick core fe pcs w s=Some out->Holds mode fe pcs out.
Proof.
 intros[Quiet Bounds]Run;split.
 - exact(proj1(SourceDiagnosticPoolReferenceMacroCorrect.tick core fe pcs s w out Quiet Run)).
 - exact(B.tick mode fe pcs(erased s)w(erased out)Bounds(erased_tick fe pcs s w out Quiet Run)).
Qed.
Lemma next_none fe pcs s:Holds mode fe pcs s->next core fe pcs s=None->finished s=true.
Proof.
 intros[Quiet Bounds];unfold next;destruct(D.choose(Old.workers(erased s)))as[w|]eqn:Choice.
 - destruct(D.selected(Old.workers(erased s))w Choice)as[t[At Active]].
   destruct(B.available mode fe pcs(erased s)w t Bounds At Active)as[fine Fine].
   unfold erased in Fine;rewrite <-(SourceDiagnosticPoolProjection.tick mode core related fe pcs w(project s))in Fine.
   destruct(P.tick core fe pcs w(project s))as[mid|]eqn:Step;[|discriminate].
   destruct(SourceDiagnosticPoolReferenceMacroAvailable.available core fe pcs s w mid Quiet Step)as[out Run].
   rewrite Run;discriminate.
 - intro;pose proof(D.none(Old.workers(erased s))Choice)as Finished.
   change(Old.finished(erased s)=true)in Finished;unfold erased in Finished.
   rewrite SourceDiagnosticPoolCollected.finished_erasure,
     SourceDiagnosticPoolReferenceCollected.finished_project in Finished;exact Finished.
Qed.
Lemma decreases fe pcs s w out:S.Settled s->M.tick core fe pcs w s=Some out->measure out<measure s.
Proof.
 intros Quiet Run;exact(CachedPoolInterleavingMeasure.tick mode fe pcs(erased s)w(erased out)
   (erased_tick fe pcs s w out Quiet Run)).
Qed.
Theorem terminated fe pcs fuel:forall s,measure s<=fuel->Holds mode fe pcs s->finished(drive core fe pcs fuel s)=true.
Proof.
 induction fuel;intros s Bound Valid;cbn[drive].
 - destruct(next core fe pcs s)as[out|]eqn:Next.
   + destruct(next_step core fe pcs s out Next)as[w Tick];pose proof(decreases fe pcs s w out(proj1 Valid)Tick);lia.
   + exact(next_none fe pcs s Valid Next).
 - destruct(next core fe pcs s)as[out|]eqn:Next.
   + destruct(next_step core fe pcs s out Next)as[w Tick];apply IHfuel.
     * pose proof(decreases fe pcs s w out(proj1 Valid)Tick);lia.
     * exact(preserves fe pcs s w out Valid Tick).
   + exact(next_none fe pcs s Valid Next).
Qed.
Theorem complete fe pcs count:Runs core fe pcs(initial count(length pcs))(execute core fe pcs count) /\
 finished(execute core fe pcs count)=true.
Proof. split;[apply trace|apply terminated;[lia|apply initial_holds]]. Qed.
End Related.
End SourceDiagnosticPoolReferenceDrive.
Print Assumptions SourceDiagnosticPoolReferenceDrive.complete.
