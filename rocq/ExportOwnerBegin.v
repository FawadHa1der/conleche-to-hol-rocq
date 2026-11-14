(** The initial coordinator branches: actual gather, after0 and finite
    roundsLoop results. The relation records IO reply values, not a scheduler. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ExportRoundsWindow ExportRoundsAssembly ExportRoundsWindowInvariant
 ExportOwnerStart ExportOwnerGather ExportOwnerCollected ExportOwnerRounds.
Import ListNotations.
Unset Implicit Arguments.
Module ExportOwnerBegin.
Definition gather defaults width P c bs replies:=ExportOwnerGather.go ExportOwnerStart.Payload
 (ExportOwnerStart.R0Q defaults width P c)bs replies(fun _=>None)[].
Definition zero defaults c(vs:list ExportOwnerStart.Payload):=ExportRoundsAssembly.ofRound0 defaults c(map fst vs).
Definition guard defaults c vs:=ExportRoundsAssembly.after0(zero defaults c vs)(map fst vs).
Definition rounds defaults width P c bs vs result:=ExportOwnerRounds.Runs defaults width P bs(zero defaults c vs)
 (map(fun x=>fst(snd x))vs)0 result.
Inductive Runs defaults width P c bs:option(list ExportOwnerStart.Payload*ExportRoundsWindow.Win*nat)->Prop:=
 |missing:forall replies,gather defaults width P c bs replies=None->Runs defaults width P c bs None
 |rejected:forall replies vs,gather defaults width P c bs replies=Some vs->guard defaults c vs=false->Runs defaults width P c bs None
 |stalled:forall replies vs,gather defaults width P c bs replies=Some vs->guard defaults c vs=true->
   rounds defaults width P c bs vs None->Runs defaults width P c bs None
 |completed:forall replies vs W nr,gather defaults width P c bs replies=Some vs->guard defaults c vs=true->
   rounds defaults width P c bs vs(Some(W,nr))->Runs defaults width P c bs(Some(vs,W,nr)).
Theorem successful defaults width P c bs vs W nr:Runs defaults width P c bs(Some(vs,W,nr))->
 exists replies,gather defaults width P c bs replies=Some vs/\guard defaults c vs=true/\rounds defaults width P c bs vs(Some(W,nr)).
Proof. intro Run;inversion Run;subst; eauto. Qed.
Theorem invariant defaults width P c bs vs W nr:Runs defaults width P c bs(Some(vs,W,nr))->
 ExportRoundsWindowInvariant.WinInv defaults width P bs W/\ExportRoundsWindow.c0 W=c.
Proof.
 intro Run;destruct(successful defaults width P c bs vs W nr Run)as[replies[Gather[Guard Rounds]]].
 pose proof(ExportOwnerCollected.round0 defaults width P c bs replies vs Gather Guard)as Initial.
 exact(ExportOwnerRounds.successful defaults width P bs _ _ _ _ Rounds Initial W nr eq_refl).
Qed.
End ExportOwnerBegin.
Print Assumptions ExportOwnerBegin.invariant.
