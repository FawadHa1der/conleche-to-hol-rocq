(** The source gather contracts now feed actual window assembly, later-round
    updates and global finish publication, on the coordinator's original bytes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsZero ExportRoundsLater ExportRoundsWindow ExportRoundsWindowRound ExportRoundsPending
 ExportRoundsAssembly ExportRoundsWindowInvariant ExportRoundsWindowUpdate ExportRoundsFinishing ExportRoundsGlobal
 ExportRoundsGlobalWindow ExportRoundsByteWindow ExportOwnerReply ExportOwnerGather ExportOwnerStart ExportOwnerRound.
Import ListNotations ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportOwnerCollected.
Theorem round0 defaults width P c0 bs replies vs:
 ExportOwnerGather.go ExportOwnerStart.Payload(ExportOwnerStart.R0Q defaults width P c0)bs replies(fun _=>None)[]=Some vs->
 ExportRoundsAssembly.after0(ExportRoundsAssembly.ofRound0 defaults c0(map fst vs))(map fst vs)=true->
 WinInv defaults width P bs(ExportRoundsAssembly.ofRound0 defaults c0(map fst vs)).
Proof.
 intros Gather Guard;destruct(ExportOwnerGather.gathered _ _ _ _ _ _ Gather)as[Size Checked].
 apply ExportRoundsWindowInvariant.ofRound0;[rewrite length_map;exact Size| |exact Guard].
 intros c b Found;assert(Inside:c<length vs)by(rewrite Size;apply nth_error_Some;rewrite Found;discriminate).
 assert(At:nth_error vs c=Some(nth c vs ExportOwnerStart.defaultPayload))by(apply nth_error_nth';exact Inside).
 rewrite(nth_error_map fst c vs).
 exact(eq_trans(f_equal(option_map (@fst ExportRoundsZero.R0(nat*nat)))At)(f_equal Some(proj1(Checked c b _ Found At)))).
Qed.
Lemma idle defaults width P W c b:ExportOwnerRound.RRQ defaults width P W c b(ExportRoundsLater.initial W c,0).
Proof.
 exists[];split;[intros Good pe Impossible;contradiction|split;reflexivity].
Qed.
Definition idleDefault defaults width P W c:option{v:ExportOwnerRound.Payload|forall b,ExportOwnerRound.RRQ defaults width P W c b v}:=
 Some(exist _ (ExportRoundsLater.initial W c,0)(idle defaults width P W c)).
Theorem later defaults width P bs W replies vs:WinInv defaults width P bs W->
 ExportOwnerGather.go ExportOwnerRound.Payload(ExportOwnerRound.RRQ defaults width P W)bs replies(idleDefault defaults width P W)[]=Some vs->
 WinInv defaults width P bs(ExportRoundsAssembly.setWindow W(map fst vs)).
Proof.
 intros Inv Gather;destruct(ExportOwnerGather.gathered _ _ _ _ _ _ Gather)as[Size Checked].
 apply ExportRoundsWindowUpdate.setWindow;[exact Inv|exact(eq_trans(length_map fst vs)(eq_trans Size(eq_sym(count _ _ _ _ _ Inv))))|].
 intros c b r Found At.
 assert(Inside:c<length vs)by(rewrite Size;apply nth_error_Some;rewrite Found;discriminate).
 set(x:=nth c vs ExportOwnerRound.defaultPayload).
 assert(Value:nth_error vs c=Some x)by(apply nth_error_nth';exact Inside).
 assert(MapAt:nth_error(map fst vs)c=Some(fst x)).
 {exact(eq_trans(nth_error_map fst c vs)(f_equal(option_map (@fst ExportRoundsLater.RR nat))Value)). }
 pose proof(eq_trans(eq_sym MapAt)At)as Equal;injection Equal as Equal;subst r;exact(Checked c b x Found Value).
Qed.
Theorem finished defaults width P bs W replies ps:
 ExportOwnerGather.go ExportRoundsFinishing.FinPart(ExportRoundsFinishing.FinOK defaults width P W(length bs))bs replies(fun _=>None)[]=Some ps->
 ExportRoundsFinishing.AllFinished defaults width P bs W ps.
Proof.
 intro Gather;destruct(ExportOwnerGather.gathered _ _ _ _ _ _ Gather)as[Size Checked].
 split;[exact Size|intros c b x Found At;rewrite Size;exact(Checked c b x Found At)].
Qed.
Theorem window defaults width g bs W replies ps:ExportRoundsGlobal.GOK width g->WinInv defaults width(ExportRoundsGlobal.prior g)bs W->
 ExportRoundsWindow.c0 W=ExportRoundsGlobal.counters g->0<length bs->
 ExportRoundsGlobal.total g+ExportRoundsByteWindow.byteSize bs<width->
 ExportOwnerGather.go ExportRoundsFinishing.FinPart(ExportRoundsFinishing.FinOK defaults width(ExportRoundsGlobal.prior g)W(length bs))bs replies(fun _=>None)[]=Some ps->
 ExportRoundsGlobal.GOK width(ExportRoundsGlobalWindow.after width g bs W ps).
Proof.
 intros Global Inv Start Positive Size Gather;apply ExportRoundsGlobalWindow.window with(defaults:=defaults);try assumption.
 apply finished with(replies:=replies);exact Gather.
Qed.
End ExportOwnerCollected.
Print Assumptions ExportOwnerCollected.round0.
Print Assumptions ExportOwnerCollected.later.
Print Assumptions ExportOwnerCollected.window.
