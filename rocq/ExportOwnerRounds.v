(** Exact coordinator roundsLoop value controls over finite sequences of owner
    replies. The IO scheduler supplies replies; gather enforces their original
    byte/index contracts. No termination claim is inferred from those contracts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ExportRoundsLater ExportRoundsWindow ExportRoundsAssembly ExportRoundsWindowInvariant
 ExportOwnerReply ExportOwnerGather ExportOwnerRound ExportOwnerCollected.
Import ListNotations ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportOwnerRounds.
Definition ready nps:=forallb(fun n=>n=?0)nps.
Inductive Decision:=Done(W:ExportRoundsWindow.Win)(rounds:nat)|Failed|More(W:ExportRoundsWindow.Win)(pending:list nat)(rounds:nat).
Definition step defaults width P bs W nps r replies:=
 if ready nps then Done W r else
 match ExportOwnerGather.go ExportOwnerRound.Payload(ExportOwnerRound.RRQ defaults width P W)bs replies(ExportOwnerCollected.idleDefault defaults width P W)[]with
 |None=>Failed|Some vs=>let rrs:=map fst vs in
 if fold_left(fun a o=>a+ExportRoundsLater.progress o)rrs 0=?0 then Failed else
 if length rrs=?ExportRoundsWindow.chunks W then More(ExportRoundsAssembly.setWindow W rrs)(map snd vs)(S r)else Failed end.
Definition Good defaults width P bs W decision:=match decision with
 |Failed=>True|Done next _|More next _ _=>WinInv defaults width P bs next/\ExportRoundsWindow.c0 next=ExportRoundsWindow.c0 W end.
Theorem step_good defaults width P bs W nps r replies:WinInv defaults width P bs W->
 Good defaults width P bs W(step defaults width P bs W nps r replies).
Proof.
 intro Inv;unfold step;destruct(ready nps);[split;[exact Inv|reflexivity]|].
 destruct(ExportOwnerGather.go ExportOwnerRound.Payload(ExportOwnerRound.RRQ defaults width P W)bs replies(ExportOwnerCollected.idleDefault defaults width P W)[])as[vs|]eqn:Gather;[|exact I].
 destruct(fold_left(fun a o=>a+ExportRoundsLater.progress o)(map fst vs)0=?0);[exact I|].
 destruct(length(map fst vs)=?ExportRoundsWindow.chunks W);[split;[eapply ExportOwnerCollected.later;[exact Inv|exact Gather]|reflexivity]|exact I].
Qed.
Inductive Runs defaults width P bs:ExportRoundsWindow.Win->list nat->nat->option(ExportRoundsWindow.Win*nat)->Prop:=
 |done:forall W nps r replies next r',step defaults width P bs W nps r replies=Done next r'->Runs defaults width P bs W nps r(Some(next,r'))
 |failed:forall W nps r replies,step defaults width P bs W nps r replies=Failed->Runs defaults width P bs W nps r None
 |more:forall W nps r replies next ps r' result,step defaults width P bs W nps r replies=More next ps r'->
  Runs defaults width P bs next ps r' result->Runs defaults width P bs W nps r result.
Theorem successful defaults width P bs W nps r result:Runs defaults width P bs W nps r result->
 WinInv defaults width P bs W->forall next r',result=Some(next,r')->
 WinInv defaults width P bs next/\ExportRoundsWindow.c0 next=ExportRoundsWindow.c0 W.
Proof.
 intro Run;induction Run;intros Inv final count Equal.
 - inversion Equal;subst;pose proof(step_good defaults width P bs W nps r replies Inv)as Good;rewrite H in Good;exact Good.
 - discriminate.
 - pose proof(step_good defaults width P bs W nps r replies Inv)as Good;rewrite H in Good;destruct Good as[Next Start].
   destruct(IHRun Next final count Equal)as[Final Same];split;[exact Final|rewrite Same;exact Start].
Qed.
End ExportOwnerRounds.
Print Assumptions ExportOwnerRounds.successful.
