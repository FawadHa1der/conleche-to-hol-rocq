(** Exact source pageGo/pageOf control, including prior slots, cursor hints,
    fallback lookup and default fillers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsSegment ExportRoundsAdvance.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPageBuild.
Definition value A(default:A)found:=match found with Some x=>x|None=>default end.
Definition select A(s:ExportRoundsSegment.Seg A)c j:=
 if(c<?length(ExportRoundsSegment.tabs s))&&ExportRoundsSegment.holds A s c j
 then ExportRoundsSegment.atC A s c j else ExportRoundsSegment.get A s j.
Fixpoint fuel A(default:A)steps(prior:ExportRoundsPages.Pages A)(s:ExportRoundsSegment.Seg A)lo hi p i c acc:=
 match steps with
 |0=>acc|S steps=>if i<?4096 then let j:=p*4096+i in
   if j<?lo then fuel A default steps prior s lo hi p(S i)c(acc++[value A default(ExportRoundsPages.atRank A prior j)])
   else if j<?hi then
     let next:=ExportRoundsAdvance.adv(ExportRoundsSegment.starts s)(length(ExportRoundsSegment.tabs s))j c in
     fuel A default steps prior s lo hi p(S i)next(acc++[value A default(select A s next j)])
   else acc else acc end.
Definition pageGo A default prior s lo hi p i c acc:=fuel A default(4096-i)prior s lo hi p i c acc.
Definition pageOf A default prior s lo hi p:=pageGo A default prior s lo hi p 0
 (ExportRoundsSegment.findGo(ExportRoundsSegment.starts s)(Nat.max lo(p*4096))0(length(ExportRoundsSegment.tabs s)))[].
Lemma irrelevant A(default:A)steps1:forall steps2 prior s lo hi p i c acc,4096-i<=steps1->4096-i<=steps2->
 fuel A default steps1 prior s lo hi p i c acc=fuel A default steps2 prior s lo hi p i c acc.
Proof.
 induction steps1 as[|steps1 IH];intros steps2 prior s lo hi p i c acc Enough1 Enough2.
 - destruct steps2;[reflexivity|];cbn[fuel];assert(Stop:(i<?4096)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct steps2.
   + cbn[fuel];assert(Stop:(i<?4096)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[fuel];destruct(i<?4096)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance.
     destruct(p*4096+i<?lo);[apply IH;lia|];destruct(p*4096+i<?hi);[apply IH;lia|reflexivity].
Qed.
Theorem source A default prior s lo hi p i c acc:pageGo A default prior s lo hi p i c acc=
 if i<?4096 then let j:=p*4096+i in
 if j<?lo then pageGo A default prior s lo hi p(S i)c(acc++[value A default(ExportRoundsPages.atRank A prior j)])
 else if j<?hi then let next:=ExportRoundsAdvance.adv(ExportRoundsSegment.starts s)(length(ExportRoundsSegment.tabs s))j c in
 pageGo A default prior s lo hi p(S i)next(acc++[value A default(select A s next j)])else acc else acc.
Proof.
 unfold pageGo at 1;rewrite(irrelevant A default(4096-i)(S(4096-i))prior s lo hi p i c acc)by lia;cbn[fuel].
 destruct(i<?4096)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance.
 destruct(p*4096+i<?lo);[apply irrelevant;lia|];destruct(p*4096+i<?hi);[apply irrelevant;lia|reflexivity].
Qed.
End ExportRoundsPageBuild.
Print Assumptions ExportRoundsPageBuild.source.
