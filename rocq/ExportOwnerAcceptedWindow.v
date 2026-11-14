(** The source streamLoop's successful window branch, from actual gathered
    round-zero replies through later rounds and gathered finish replies. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsChunkOffsets ExportRoundsWindow ExportRoundsAssembly ExportRoundsFinishing
 ExportRoundsGlobal ExportRoundsGlobalWindow ExportRoundsByteWindow ExportOwnerGather ExportOwnerStart ExportOwnerCollected ExportOwnerRounds.
Import ListNotations ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportOwnerAcceptedWindow.
Definition lineCount(vs:list ExportOwnerStart.Payload):=fold_right Nat.add 0(map(fun x=>snd(snd x))vs).
Lemma map_points A B C(f:A->C)(g:B->C)xs:forall ys,length xs=length ys->
 (forall i x y,nth_error xs i=Some x->nth_error ys i=Some y->f x=g y)->map f xs=map g ys.
Proof.
 induction xs as[|x xs IH];intros[|y ys]Size Point;cbn[length]in Size;try discriminate;[reflexivity|].
 cbn[map];f_equal;[exact(Point 0 x y eq_refl eq_refl)|].
 apply IH;[lia|intros i a b AFound BFound;exact(Point(S i)a b AFound BFound)].
Qed.
Theorem lines defaults width P c0 bs replies vs:
 ExportOwnerGather.go ExportOwnerStart.Payload(ExportOwnerStart.R0Q defaults width P c0)bs replies(fun _=>None)[]=Some vs->
 lineCount vs=length(ExportRoundsChunkOffsets.chunkRecs width bs).
Proof.
 intro Gather;destruct(ExportOwnerGather.gathered _ _ _ _ _ _ Gather)as[Size Checked].
 rewrite ExportRoundsGlobalWindow.line_count;unfold lineCount;f_equal;apply map_points;[exact Size|].
 intros c x b X B;exact(proj2(Checked c b x B X)).
Qed.
Definition next(width:nat)g bs W vs ps:=mkGSt(ExportRoundsFinishing.published(prior g)W ps)(ExportRoundsWindow.cEnd W)
 (declarations g++ExportRoundsFinishing.joinD ps)(lineNo g+lineCount vs)(total g+ExportRoundsByteWindow.byteSize bs).
Theorem accepted defaults width g bs replies vs W nr finishReplies ps:GOK width g->
 ExportOwnerGather.go ExportOwnerStart.Payload(ExportOwnerStart.R0Q defaults width(prior g)(counters g))bs replies(fun _=>None)[]=Some vs->
 ExportRoundsAssembly.after0(ExportRoundsAssembly.ofRound0 defaults(counters g)(map fst vs))(map fst vs)=true->
 ExportOwnerRounds.Runs defaults width(prior g)bs(ExportRoundsAssembly.ofRound0 defaults(counters g)(map fst vs))(map(fun x=>fst(snd x))vs)0(Some(W,nr))->
 ExportOwnerGather.go ExportRoundsFinishing.FinPart(ExportRoundsFinishing.FinOK defaults width(prior g)W(length bs))bs finishReplies(fun _=>None)[]=Some ps->
 0<length bs->total g+ExportRoundsByteWindow.byteSize bs<width->GOK width(next width g bs W vs ps).
Proof.
 intros Global Gather Guard Rounds Finish Positive Size.
 pose proof(ExportOwnerCollected.round0 defaults width(prior g)(counters g)bs replies vs Gather Guard)as Zero.
 destruct(ExportOwnerRounds.successful defaults width(prior g)bs _ _ _ _ Rounds Zero W nr eq_refl)as[Inv Start].
 unfold next;rewrite(lines defaults width(prior g)(counters g)bs replies vs Gather).
 apply ExportOwnerCollected.window with(defaults:=defaults)(replies:=finishReplies);[exact Global|exact Inv|exact Start|exact Positive|exact Size|exact Finish].
Qed.
End ExportOwnerAcceptedWindow.
Print Assumptions ExportOwnerAcceptedWindow.accepted.
