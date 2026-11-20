(** Every successful bundled operation is an execution of the original
    reference pool; composing the computed schedule supplies its concrete run. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import CachedPoolReferences CachedPoolReferenceMacro CachedPoolReferenceMacroCorrect
 CachedPoolReferenceSettled CachedPoolReferenceInvocations CachedPoolReferenceCallRuns CachedPoolReferenceDrive
 SourceRefAtomic SourceRefHistory SourceRefProtocol CachedPoolInterleaving CachedPoolOne.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolReferenceMacroRuns.
Import CachedPoolReferences.
Module M:=CachedPoolReferenceMacro.
Module I:=CachedPoolReferenceInvocations.
Module D:=CachedPoolReferenceDrive.
Module S:=CachedPoolReferenceSettled.
Lemma trans mode fe pcs s mid out:Runs mode fe pcs s mid->Runs mode fe pcs mid out->Runs mode fe pcs s out.
Proof. intros First;induction First;intro Last;[exact Last|eapply step;eauto]. Qed.
Theorem tick mode fe pcs s w out:Good s->M.tick mode fe pcs w s=Some out->Runs mode fe pcs s out.
Proof.
 intros[Next[Limit _]]Run;unfold M.tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 destruct t as[fuel stage history result];cbn[control remaining claims rows]in Run.
 destruct stage as[p| |k|k observed r];try discriminate.
 destruct p as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
 - eapply step with(w:=w);[unfold CachedPoolReferences.tick;rewrite At;exact Run|constructor].
 - destruct(SourceRefAtomic.run w H.claim(nextRef s))as[[ref k]|]eqn:Call;[|discriminate].
   inversion Run;subst out;exact(I.claim mode fe pcs s w(mkWorker(S fuel)(Plain P.Idle)history result)fuel ref k At eq_refl eq_refl Next Call).
 - destruct(SourceRefAtomic.run w H.Get(limitRef s))as[[ref observed]|]eqn:Call;[|discriminate].
   inversion Run;subst out;exact(I.read mode fe pcs s w(mkWorker fuel(Plain(P.Claimed k))history result)k ref observed At eq_refl Limit Call).
 - eapply step with(w:=w);[unfold CachedPoolReferences.tick;rewrite At;exact Run|constructor].
 - destruct(CachedPoolOne.bad nat r)eqn:Bad.
   + destruct(SourceRefAtomic.run w(H.lower k)(limitRef s))as[[ref value]|]eqn:Call;[|discriminate].
     inversion Run;subst out;exact(I.lower mode fe pcs s w(mkWorker fuel(Plain(P.Computed k observed r))history result)
      k observed r ref value At eq_refl Bad Limit Call).
   + eapply step with(w:=w);[unfold CachedPoolReferences.tick;rewrite At;cbn[control];rewrite Bad;exact Run|constructor].
 - eapply step with(w:=w);[unfold CachedPoolReferences.tick;rewrite At;exact Run|constructor].
Qed.
Theorem runs mode fe pcs s out:D.Runs mode fe pcs s out->S.Settled s->Runs mode fe pcs s out.
Proof.
 intro Trace;induction Trace;intro Quiet;[constructor|].
 eapply trans;[eapply tick;[exact(proj1 Quiet)|exact H]|apply IHTrace].
 exact(proj1(CachedPoolReferenceMacroCorrect.tick mode fe pcs s w mid Quiet H)).
Qed.
Theorem complete mode fe pcs count:Runs mode fe pcs(initial count(length pcs))(D.execute mode fe pcs count) /\
 finished(D.execute mode fe pcs count)=true.
Proof.
 destruct(D.complete mode fe pcs count)as[Trace Finished];split;[apply runs;[exact Trace|apply S.initial]|exact Finished].
Qed.
End CachedPoolReferenceMacroRuns.
Print Assumptions CachedPoolReferenceMacroRuns.tick.
Print Assumptions CachedPoolReferenceMacroRuns.complete.
