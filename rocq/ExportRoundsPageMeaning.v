(** The exact page builder emits its prior/window values in rank order;
    cursor advancement changes no observable slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsKeysFind ExportRoundsSegment ExportRoundsSegmentHeld ExportRoundsPageBuild.
Import ListNotations ExportRoundsPageBuild.
Unset Implicit Arguments.
Module ExportRoundsPageMeaning.
Definition entry A(default:A)prior s lo j:=value A default
 (if j<?lo then ExportRoundsPages.atRank A prior j else ExportRoundsSegment.get A s j).
Fixpoint prefix A(f:nat->A)steps hi p i:=match steps with
 |0=>[]|S steps=>if i<?4096 then let j:=p*4096+i in
   if j<?hi then f j::prefix A f steps hi p(S i)else[]else[]end.
Theorem selected A(s:ExportRoundsSegment.Seg A)c j:
 ExportRoundsKeysFind.Ordered(ExportRoundsSegment.starts s)->length(ExportRoundsSegment.tabs s)<length(ExportRoundsSegment.starts s)->
 select A s c j=ExportRoundsSegment.get A s j.
Proof.
 intros Order Length;unfold select;destruct((c<?length(ExportRoundsSegment.tabs s))&&ExportRoundsSegment.holds A s c j)eqn:Here;[|reflexivity].
 apply Bool.andb_true_iff in Here as[Bound Held];apply Nat.ltb_lt in Bound;symmetry.
 apply ExportRoundsSegmentHeld.get_holds;assumption.
Qed.
Theorem fuel_values A(default:A)steps:forall prior s lo hi p i c acc,lo<=hi->
 ExportRoundsKeysFind.Ordered(ExportRoundsSegment.starts s)->length(ExportRoundsSegment.tabs s)<length(ExportRoundsSegment.starts s)->
 fuel A default steps prior s lo hi p i c acc=acc++prefix A(entry A default prior s lo)steps hi p i.
Proof.
 induction steps as[|steps IH];intros prior s lo hi p i c acc Bounds Order Length;[cbn[fuel prefix];rewrite app_nil_r;reflexivity|].
 cbn[fuel prefix];destruct(i<?4096)eqn:Inside;[|rewrite app_nil_r;reflexivity].
 destruct(p*4096+i<?lo)eqn:Old.
 - assert(High:(p*4096+i<?hi)=true)by(apply Nat.ltb_lt;apply Nat.ltb_lt in Old;lia);rewrite High.
   rewrite IH by assumption;unfold entry;rewrite Old;rewrite<-app_assoc;reflexivity.
 - destruct(p*4096+i<?hi)eqn:Window;[|rewrite app_nil_r;reflexivity].
   rewrite IH by assumption;rewrite selected by assumption;unfold entry;rewrite Old;rewrite<-app_assoc;reflexivity.
Qed.
Theorem page_values A default prior s lo hi p:lo<=hi->
 ExportRoundsKeysFind.Ordered(ExportRoundsSegment.starts s)->length(ExportRoundsSegment.tabs s)<length(ExportRoundsSegment.starts s)->
 pageOf A default prior s lo hi p=prefix A(entry A default prior s lo)4096 hi p 0.
Proof. intros;unfold pageOf,pageGo;rewrite fuel_values by assumption;reflexivity. Qed.
End ExportRoundsPageMeaning.
Print Assumptions ExportRoundsPageMeaning.page_values.
