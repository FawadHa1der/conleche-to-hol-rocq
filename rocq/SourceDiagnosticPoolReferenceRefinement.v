(** Concrete reference protocol steps refine the source worker schedule.
    Waiting and taking ownership are stutters; reference returns are the
    corresponding claim, limit read, or minimum-update transition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceFrames SourceDiagnosticPoolReferenceValid
 SourceRefProtocol SourceRefHistory SourceRefCalls CachedPoolInterleaving CachedPoolOne CachedPoolResults ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceRefinement.
Import SourceDiagnosticPoolReferences.
Lemma next_stutter s ref w old next:nth_error(workers s)w=Some old->projectWorker next=projectWorker old->
 project(withNext s ref R.Silent(ExportRoundsSet.set Worker(workers s)w next))=project s.
Proof.
 intros At Equal;unfold project,withNext;cbn[cursorShadow limitShadow workers after].
 rewrite CachedPoolResults.set_map,Equal.
 assert(Mapped:nth_error(map projectWorker(workers s))w=Some(projectWorker old))by(rewrite nth_error_map,At;reflexivity).
 rewrite(SourceDiagnosticPoolReferenceFrames.set_same _ _ w(projectWorker old)Mapped);reflexivity.
Qed.
Lemma limit_stutter s ref w old next:nth_error(workers s)w=Some old->projectWorker next=projectWorker old->
 project(withLimit s ref R.Silent(ExportRoundsSet.set Worker(workers s)w next))=project s.
Proof.
 intros At Equal;unfold project,withLimit;cbn[cursorShadow limitShadow workers after].
 rewrite CachedPoolResults.set_map,Equal.
 assert(Mapped:nth_error(map projectWorker(workers s))w=Some(projectWorker old))by(rewrite nth_error_map,At;reflexivity).
 rewrite(SourceDiagnosticPoolReferenceFrames.set_same _ _ w(projectWorker old)Mapped);reflexivity.
Qed.
Theorem tick mode fe pcs s w out:Good s->SourceDiagnosticPoolReferences.tick mode fe pcs w s=Some out->
 project out=project s \/ P.tick mode fe pcs w(project s)=Some(project out).
Proof.
 intros Valid Run;destruct Valid as[Next[Limit All]];unfold SourceDiagnosticPoolReferences.tick in Run.
 destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 pose proof(All w t At)as Local;pose proof(project_at s w t At)as View.
 destruct t as[fuel stage history result];cbn[control remaining claims rows]in Run.
 unfold Linked,NextCall,LimitCall,ControlOk in Local;cbn[control remaining]in Local.
 destruct stage as[p| |k|k observed r];destruct Local as[NC[LC Flag]].
 - destruct p as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
   + inversion Run;subst out;right;unfold P.tick;rewrite View.
     cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows];rewrite project_update;reflexivity.
   + destruct(H.invoke w H.claim(nextRef s))as[ref|]eqn:Call;[|discriminate];inversion Run;subst out.
     left;eapply next_stutter;[exact At|reflexivity].
   + destruct(H.invoke w H.Get(limitRef s))as[ref|]eqn:Call;[|discriminate];inversion Run;subst out.
     left;eapply limit_stutter;[exact At|reflexivity].
   + destruct(nth_error pcs k)as[pc|]eqn:Found;[|discriminate];destruct(k<?observed)eqn:Guard;
     inversion Run;subst out;right;unfold P.tick;rewrite View;
     cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows];
     rewrite Found,Guard,project_update;reflexivity.
   + destruct(P.bad nat r)eqn:Bad.
     * destruct(H.invoke w(H.lower k)(limitRef s))as[ref|]eqn:Call;[|discriminate];inversion Run;subst out.
       left;eapply limit_stutter;[exact At|reflexivity].
     * inversion Run;subst out;right;unfold P.tick;rewrite View.
       cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
       unfold P.lowered;rewrite Bad;unfold project,update,P.update;
       cbn[cursorShadow limitShadow workers P.cursor P.limit P.workers];rewrite CachedPoolResults.set_map;reflexivity.
   + inversion Run;subst out;right;unfold P.tick;rewrite View.
     cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows];rewrite project_update;reflexivity.
 - destruct(R.tick w(nextRef s))as[[ref event]|]eqn:Call;[|discriminate].
   destruct(C.classification(cursorShadow s)(nextRef s)w H.claim ref event Next NC Call)as[[Silent _]|[Reply _]].
   + subst event;cbn[C.response]in Run;inversion Run;subst out;left;reflexivity.
   + cbn[C.reply H.claim fst snd]in Reply;subst event;cbn[C.response fst snd]in Run.
     destruct fuel as[|fuel];[inversion Flag|].
     right;unfold P.tick;rewrite View.
     cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     change(P.cursor(project s))with(cursorShadow s).
     destruct(nth_error pcs(cursorShadow s));inversion Run;subst out;
     unfold project,withNext;cbn[cursorShadow limitShadow workers after Nat.pred P.cursor P.limit P.workers];
     rewrite CachedPoolResults.set_map;reflexivity.
 - destruct(R.tick w(limitRef s))as[[ref event]|]eqn:Call;[|discriminate].
   destruct(C.classification(limitShadow s)(limitRef s)w H.Get ref event Limit LC Call)as[[Silent _]|[Reply _]].
   + subst event;cbn[C.response]in Run;inversion Run;subst out;left;reflexivity.
   + cbn[C.reply]in Reply;subst event;cbn[C.response]in Run;inversion Run;subst out.
     right;unfold P.tick;rewrite View.
     cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     unfold project,withLimit,P.update;cbn[cursorShadow limitShadow workers after P.cursor P.limit P.workers];
     rewrite CachedPoolResults.set_map;reflexivity.
 - destruct(R.tick w(limitRef s))as[[ref event]|]eqn:Call;[|discriminate].
   destruct(C.classification(limitShadow s)(limitRef s)w(H.lower k)ref event Limit LC Call)as[[Silent _]|[Reply _]].
   + subst event;cbn[C.response]in Run;inversion Run;subst out;left;reflexivity.
   + cbn[C.reply H.lower fst snd]in Reply;subst event;cbn[C.response fst snd]in Run;inversion Run;subst out.
     right;unfold P.tick;rewrite View.
     cbn[projectWorker control remaining claims rows P.phase P.remaining P.claims P.rows].
     unfold P.lowered;rewrite Flag;unfold project,withLimit;
     cbn[cursorShadow limitShadow workers after P.cursor P.limit P.workers];rewrite CachedPoolResults.set_map;reflexivity.
Qed.
Theorem runs mode fe pcs s out:Runs mode fe pcs s out->Good s->P.Runs mode fe pcs(project s)(project out).
Proof.
 intro Trace;induction Trace;intro Valid;[constructor|].
 specialize(IHTrace(SourceDiagnosticPoolReferenceValid.tick_valid mode fe pcs s w mid Valid H)).
 destruct(tick mode fe pcs s w mid Valid H)as[Same|Step].
 - rewrite Same in IHTrace;exact IHTrace.
 - eapply P.step;[exact Step|exact IHTrace].
Qed.
End SourceDiagnosticPoolReferenceRefinement.
Print Assumptions SourceDiagnosticPoolReferenceRefinement.runs.
