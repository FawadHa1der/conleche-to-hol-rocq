(** Every claimed counter remains owned by a worker until completion,
    then appears in that worker's exact recorded observation history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax CachedPoolSchedule ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleClaims.
Import CachedPoolSchedule.
Definition Assigned t k:=In k(map fst(claims t)) \/ match phase t with Claimed p|Read p _=>k=p|_=>False end.
Definition Owned ts k:=exists t,In t ts /\ Assigned t k.
Definition Covers s:=forall k,k<cursor s->Owned(workers s)k.
Lemma set_old ts:forall w old next,nth_error ts w=Some old->
 (forall k,Assigned old k->Assigned next k)->forall k,Owned ts k->Owned(ExportRoundsSet.set Worker ts w next)k.
Proof.
 induction ts as[|t ts IH];intros[|w]old next At Extend k[t'[Member Value]];try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst old;destruct Member as[<-|Member].
   + exists next;split;[left;reflexivity|apply Extend;exact Value].
   + exists t';split;[right;exact Member|exact Value].
 - cbn[nth_error]in At;destruct Member as[<-|Member].
   + exists t;split;[left;reflexivity|exact Value].
   + destruct(IH w old next At Extend k(ex_intro _ t'(conj Member Value)))as[out[Present Assigned]].
     exists out;split;[right;exact Present|exact Assigned].
Qed.
Lemma set_new ts w old next k:nth_error ts w=Some old->Assigned next k->Owned(ExportRoundsSet.set Worker ts w next)k.
Proof.
 intros At Value;exists next;split;[|exact Value].
 apply nth_error_In with(n:=w);rewrite ExportRoundsSet.lookup,Nat.eqb_refl.
 assert(Inside:(w<?length ts)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
 rewrite Inside;reflexivity.
Qed.
Theorem preserved mode fe pcs s w out:tick mode fe pcs w s=Some out->forall k,Owned(workers s)k->Owned(workers out)k.
Proof.
 intro Run;unfold tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - inversion Run;subst out;cbn[update workers];eapply set_old;[exact At|].
   intros j[Old|Impossible];[left;exact Old|contradiction].
 - destruct(nth_error pcs(cursor s));inversion Run;subst out;cbn[workers];eapply set_old;[exact At| |exact At|].
   + intros j[Old|Impossible];[left;exact Old|contradiction].
   + intros j[Old|Impossible];[left;cbn[claims];rewrite map_app;apply in_or_app;left;exact Old|contradiction].
 - inversion Run;subst out;cbn[update workers];eapply set_old;[exact At|intros j Value;exact Value].
 - destruct(nth_error pcs k);[|discriminate];inversion Run;subst out;cbn[workers];eapply set_old;[exact At|].
   intros j[Old|Active];left;cbn[claims];rewrite map_app;apply in_or_app.
   + left;exact Old.
   + right;cbn[phase]in Active;subst j;left;reflexivity.
Qed.
Theorem tick_preserves mode fe pcs s w out:Covers s->tick mode fe pcs w s=Some out->Covers out.
Proof.
 intros Before Run;pose proof(preserved mode fe pcs s w out Run)as Old.
 unfold tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - inversion Run;subst out;intros j Inside;apply Old,Before;exact Inside.
 - destruct(nth_error pcs(cursor s))as[pc|]eqn:Record;inversion Run;subst out;intros j Inside;
   cbn[cursor]in Inside;destruct(Nat.eq_dec j(cursor s))as[->|Different].
   + cbn[workers];eapply set_new;[exact At|right;reflexivity].
   + apply Old,Before;lia.
   + cbn[workers];eapply set_new;[exact At|left;cbn[claims];rewrite map_app;apply in_or_app;right;left;reflexivity].
   + apply Old,Before;lia.
 - inversion Run;subst out;intros j Inside;apply Old,Before;exact Inside.
 - destruct(nth_error pcs k);[|discriminate];inversion Run;subst out;intros j Inside;apply Old,Before;exact Inside.
Qed.
Theorem runs mode fe pcs s out:Covers s->Runs mode fe pcs s out->Covers out.
Proof.
 intros Before Trace;induction Trace;[exact Before|apply IHTrace;exact(tick_preserves mode fe pcs s w mid Before H)].
Qed.
End CachedPoolScheduleClaims.
Print Assumptions CachedPoolScheduleClaims.runs.
