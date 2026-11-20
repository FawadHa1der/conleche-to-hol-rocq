(** Counter/fuel bounds prevent an exhausted worker from returning before
    the shared cursor passes all records. Claimed/read indices stay valid. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedPoolSchedule CachedPoolRawEvidence ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleBounds.
Import CachedPoolSchedule.
Definition Valid n stage:=match stage with Claimed k|Read k _=>k<n|_=>True end.
Definition Good n c t:=S n<=remaining t+c /\ (phase t=Done->n<c) /\ Valid n(phase t).
Definition Holds n s:=Forall(Good n(cursor s))(workers s).
Lemma frame n c c' ts:c<=c'->Forall(Good n c)ts->Forall(Good n c')ts.
Proof.
 intros Grow All;apply Forall_impl with(P:=Good n c);[|exact All].
 intros t[Fuel[Returned Valid]];split;[lia|split;[intro Finished;specialize(Returned Finished);lia|exact Valid]].
Qed.
Lemma initial_holds count n:Holds n(initial count n).
Proof.
 unfold Holds,initial;cbn[cursor workers];induction count;constructor;[|exact IHcount].
 unfold Good;cbn[remaining phase Valid];repeat split;try discriminate;lia.
Qed.
Theorem tick mode fe pcs s w out:Holds(length pcs)s->CachedPoolSchedule.tick mode fe pcs w s=Some out->Holds(length pcs)out.
Proof.
 intros Before Run;unfold CachedPoolSchedule.tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 assert(Current:Good(length pcs)(cursor s)t).
 {apply Forall_forall with(x:=t)in Before;[exact Before|eapply nth_error_In;exact At]. }
 destruct t as[fuel stage history result];unfold Good in Current;cbn[phase remaining claims rows]in Run,Current.
 destruct Current as[Fuel[Returned Validity]].
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - inversion Run;subst out;unfold Holds,update;cbn[workers cursor];apply CachedPoolRawEvidence.set_forall;[exact Before|].
   unfold Good;cbn[remaining phase Valid];repeat split;try exact I;lia.
 - destruct(nth_error pcs(cursor s))as[pc|]eqn:Record;inversion Run;subst out;unfold Holds;cbn[workers cursor];
   apply CachedPoolRawEvidence.set_forall.
   + apply frame with(c:=cursor s);[lia|exact Before].
   + assert(Inside:cursor s<length pcs)by(apply nth_error_Some;rewrite Record;discriminate).
     unfold Good;cbn[remaining phase Valid];repeat split;try discriminate;lia.
   + apply frame with(c:=cursor s);[lia|exact Before].
   + apply nth_error_None in Record;unfold Good;cbn[remaining phase Valid];repeat split;try exact I;lia.
 - inversion Run;subst out;unfold Holds,update;cbn[workers cursor];apply CachedPoolRawEvidence.set_forall;[exact Before|].
   unfold Good;cbn[remaining phase Valid]in *;repeat split;try discriminate;assumption.
 - destruct(nth_error pcs k)as[pc|];[|discriminate];inversion Run;subst out;unfold Holds;cbn[workers cursor];
   apply CachedPoolRawEvidence.set_forall;[exact Before|].
   unfold Good;cbn[remaining phase Valid];repeat split;try discriminate;try exact I;exact Fuel.
Qed.
Theorem runs mode fe pcs s out:Holds(length pcs)s->Runs mode fe pcs s out->Holds(length pcs)out.
Proof.
 intros Before Trace;induction Trace;[exact Before|apply IHTrace;exact(tick mode fe pcs s w mid Before H)].
Qed.
Theorem size mode fe pcs s w out:CachedPoolSchedule.tick mode fe pcs w s=Some out->length(workers out)=length(workers s).
Proof.
 intro Run;unfold CachedPoolSchedule.tick in Run;destruct(nth_error(workers s)w)as[t|];[|discriminate].
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - inversion Run;subst out;cbn[update workers];apply ExportRoundsSet.size.
 - destruct(nth_error pcs(cursor s));inversion Run;subst out;cbn[workers];apply ExportRoundsSet.size.
 - inversion Run;subst out;cbn[update workers];apply ExportRoundsSet.size.
 - destruct(nth_error pcs k);[|discriminate];inversion Run;subst out;cbn[workers];apply ExportRoundsSet.size.
Qed.
Theorem runs_size mode fe pcs s out:Runs mode fe pcs s out->length(workers out)=length(workers s).
Proof. intro Trace;induction Trace;[reflexivity|rewrite IHTrace;exact(size mode fe pcs s w mid H)]. Qed.
Theorem finished_past n s:Holds n s->workers s<>[]->finished s=true->n<cursor s.
Proof.
 intros Bounds Nonempty Finished;unfold Holds in Bounds;destruct(workers s)as[|t ts]eqn:Workers;[contradiction|].
 inversion Bounds as[|t' ts' Head Tail];subst;destruct Head as[Fuel[Past Active]].
 unfold finished in Finished;rewrite Workers in Finished;cbn[forallb]in Finished.
 apply andb_true_iff in Finished as[This Rest];unfold done in This;destruct(phase t)eqn:Phase;try discriminate.
 apply Past;reflexivity.
Qed.
End CachedPoolScheduleBounds.
Print Assumptions CachedPoolScheduleBounds.finished_past.
