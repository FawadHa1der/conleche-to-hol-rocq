(** The computed reference-call schedule preserves quiescence and executes
    precisely one already verified source worker step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceSettled SourceDiagnosticPoolReferenceMacro
 SourceRefAtomic SourceRefAtomicFacts SourceRefCalls SourceRefHistory SourceRefProtocol
 SourceDiagnosticPoolInterleaving CachedPoolOne CachedPoolResults ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceMacroCorrect.
Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceSettled.
Module F:=SourceRefAtomicFacts.
Module A:=SourceRefAtomic.
Lemma atomic w op value s ref result:R.Good value s->F.AllQuiet s->A.run w op s=Some(ref,result)->
 result=fst(C.answer op value) /\ R.Good(snd(C.answer op value))ref /\ F.AllQuiet ref.
Proof.
 intros Valid Quiet Run;destruct(F.completes w op value s Valid Quiet)as[next[result0[Call[Result[GoodNext[QuietNext _]]]]]].
 rewrite Run in Call;injection Call as Eref Eresult;rewrite Eref,Eresult;split;[exact Result|split;assumption].
Qed.
Lemma pure_settled s w next:Settled s->PlainWorker next->Settled(update s w next).
Proof.
 intros[[Next[Limit _]][NQuiet[LQuiet All]]]New;apply assembled;try assumption.
 apply plain_set;assumption.
Qed.
Theorem tick mode fe pcs s w out:Settled s->SourceDiagnosticPoolReferenceMacro.tick mode fe pcs w s=Some out->
 Settled out /\ P.tick mode fe pcs w(project s)=Some(project out).
Proof.
 intros SettledS Run;pose proof SettledS as[[Next[Limit _]][NQuiet[LQuiet All]]].
 unfold SourceDiagnosticPoolReferenceMacro.tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 pose proof(project_at s w t At)as View.
 destruct t as[fuel stage history result];cbn[control remaining claims rows]in Run.
 destruct stage as[p| |k|k observed r];try discriminate.
 destruct p as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
 - inversion Run;subst out;split.
   + apply pure_settled;[exact SettledS|exists P.Done;reflexivity].
   + unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     rewrite project_update;reflexivity.
 - destruct(A.run w H.claim(nextRef s))as[[ref k]|]eqn:Call;[|discriminate].
   destruct(atomic w H.claim(cursorShadow s)(nextRef s)ref k Next NQuiet Call)as[Result[GoodRef QuietRef]].
   cbn[C.answer H.claim fst snd]in Result,GoodRef;subst k.
   destruct(nth_error pcs(cursorShadow s))eqn:Found;inversion Run;subst out;split.
   + apply assembled;try assumption;apply plain_set;[exact All|eexists;reflexivity].
   + unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     change(P.cursor(project s))with(cursorShadow s);rewrite Found.
     unfold project,withNext;cbn[cursorShadow limitShadow workers after P.cursor P.limit P.workers];rewrite CachedPoolResults.set_map;reflexivity.
   + apply assembled;try assumption;apply plain_set;[exact All|eexists;reflexivity].
   + unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     change(P.cursor(project s))with(cursorShadow s);rewrite Found.
     unfold project,withNext;cbn[cursorShadow limitShadow workers after P.cursor P.limit P.workers];rewrite CachedPoolResults.set_map;reflexivity.
 - destruct(A.run w H.Get(limitRef s))as[[ref observed]|]eqn:Call;[|discriminate].
   destruct(atomic w H.Get(limitShadow s)(limitRef s)ref observed Limit LQuiet Call)as[Result[GoodRef QuietRef]].
   cbn[C.answer]in Result,GoodRef;subst observed;inversion Run;subst out;split.
   + apply assembled;try assumption;apply plain_set;[exact All|eexists;reflexivity].
   + unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     unfold project,withLimit,P.update;cbn[cursorShadow limitShadow workers after P.cursor P.limit P.workers];rewrite CachedPoolResults.set_map;reflexivity.
 - destruct(nth_error pcs k)as[pc|]eqn:Found;[|discriminate];destruct(k<?observed)eqn:Guard;
   inversion Run;subst out;split.
   + apply pure_settled;[exact SettledS|eexists;reflexivity].
   + unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     rewrite Found,Guard,project_update;reflexivity.
   + apply pure_settled;[exact SettledS|eexists;reflexivity].
   + unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     rewrite Found,Guard,project_update;reflexivity.
 - destruct(P.bad nat r)eqn:Bad.
   + destruct(A.run w(H.lower k)(limitRef s))as[[ref result0]|]eqn:Call;[|discriminate].
     destruct(atomic w(H.lower k)(limitShadow s)(limitRef s)ref result0 Limit LQuiet Call)as[Result[GoodRef QuietRef]].
     cbn[C.answer H.lower fst snd]in Result,GoodRef;inversion Run;subst out;split.
     * apply assembled;try assumption;apply plain_set;[exact All|eexists;reflexivity].
     * unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
       unfold P.lowered;rewrite Bad;unfold project,withLimit;
       cbn[cursorShadow limitShadow workers after P.cursor P.limit P.workers];rewrite CachedPoolResults.set_map;reflexivity.
   + inversion Run;subst out;split.
     * apply pure_settled;[exact SettledS|eexists;reflexivity].
     * unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
       unfold P.lowered;rewrite Bad;unfold project,update,P.update;
       cbn[cursorShadow limitShadow workers P.cursor P.limit P.workers];rewrite CachedPoolResults.set_map;reflexivity.
 - inversion Run;subst out;split.
   + apply pure_settled;[exact SettledS|eexists;reflexivity].
   + unfold P.tick;rewrite View;cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     rewrite project_update;reflexivity.
Qed.
End SourceDiagnosticPoolReferenceMacroCorrect.
Print Assumptions SourceDiagnosticPoolReferenceMacroCorrect.tick.
