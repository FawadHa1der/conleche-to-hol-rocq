(** A source worker step can be implemented by terminating reference calls
    whenever the reference scheduler is between calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceSettled SourceDiagnosticPoolReferenceMacro
 SourceRefAtomic SourceRefAtomicFacts SourceRefCalls SourceRefHistory SourceRefProtocol
 SourceDiagnosticPoolInterleaving CachedPoolOne ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceMacroAvailable.
Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceSettled.
Module F:=SourceRefAtomicFacts.
Module A:=SourceRefAtomic.
Theorem available mode fe pcs s w fine:Settled s->P.tick mode fe pcs w(project s)=Some fine->
 exists out,SourceDiagnosticPoolReferenceMacro.tick mode fe pcs w s=Some out.
Proof.
 intros SettledS Fine;pose proof SettledS as[[Next[Limit _]][NQuiet[LQuiet All]]].
 unfold SourceDiagnosticPoolReferenceMacro.tick;destruct(nth_error(workers s)w)as[t|]eqn:At.
 2:{unfold P.tick,project in Fine;cbn[P.workers]in Fine;rewrite nth_error_map,At in Fine;discriminate. }
 pose proof(project_at s w t At)as View.
 pose proof(worker_plain s w t SettledS At)as[p PlainT].
 unfold P.tick in Fine;rewrite View in Fine.
 destruct t as[fuel stage history result];cbn[control]in PlainT;subst stage.
 cbn[control remaining claims rows projectWorker P.phase P.remaining P.claims P.rows]in Fine |- *.
 destruct p as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
 - eexists;reflexivity.
 - destruct(F.completes w H.claim(cursorShadow s)(nextRef s)Next NQuiet)as[ref[k[Call _]]].
   rewrite Call;destruct(nth_error pcs k);eexists;reflexivity.
 - destruct(F.completes w H.Get(limitShadow s)(limitRef s)Limit LQuiet)as[ref[observed[Call _]]].
   rewrite Call;eexists;reflexivity.
 - destruct(nth_error pcs k);[destruct(k<?observed);eexists;reflexivity|discriminate].
 - destruct(P.bad nat r).
   + destruct(F.completes w(H.lower k)(limitShadow s)(limitRef s)Limit LQuiet)as[ref[value[Call _]]].
     rewrite Call;eexists;reflexivity.
   + eexists;reflexivity.
 - eexists;reflexivity.
Qed.
End SourceDiagnosticPoolReferenceMacroAvailable.
Print Assumptions SourceDiagnosticPoolReferenceMacroAvailable.available.
