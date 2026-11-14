(** Exact page length and every published slot, including a partial final page. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsKeysFind ExportRoundsSegment ExportRoundsPageBuild ExportRoundsPageMeaning.
Import ListNotations ExportRoundsPageMeaning.
Unset Implicit Arguments.
Module ExportRoundsPageSlots.
Lemma prefix_length A(f:nat->A)steps:forall hi p i,
 length(prefix A f steps hi p i)=Nat.min steps(Nat.min(4096-i)(hi-(p*4096+i))).
Proof.
 induction steps as[|steps IH];intros hi p i;[reflexivity|];cbn[prefix].
 destruct(i<?4096)eqn:Inside.
 - apply Nat.ltb_lt in Inside;destruct(p*4096+i<?hi)eqn:High.
   + apply Nat.ltb_lt in High;cbn[length];rewrite IH;lia.
   + apply Nat.ltb_ge in High;cbn[length];lia.
 - apply Nat.ltb_ge in Inside;cbn[length];lia.
Qed.
Lemma prefix_slot A(f:nat->A)steps:forall hi p i k,k<length(prefix A f steps hi p i)->
 nth_error(prefix A f steps hi p i)k=Some(f(p*4096+i+k)).
Proof.
 induction steps as[|steps IH];intros hi p i k Bound;[cbn[prefix length]in Bound;lia|].
 cbn[prefix]in *;destruct(i<?4096);[|cbn[length]in Bound;lia].
 destruct(p*4096+i<?hi);[|cbn[length]in Bound;lia].
 destruct k as[|k];cbn[nth_error];[rewrite Nat.add_0_r;reflexivity|].
 rewrite IH by(cbn[length]in Bound;lia);f_equal;f_equal;lia.
Qed.
Theorem length A default prior s lo hi p:lo<=hi->
 ExportRoundsKeysFind.Ordered(ExportRoundsSegment.starts s)->List.length(ExportRoundsSegment.tabs s)<List.length(ExportRoundsSegment.starts s)->
 List.length(ExportRoundsPageBuild.pageOf A default prior s lo hi p)=Nat.min 4096(hi-p*4096).
Proof.
 intros;rewrite page_values by assumption;rewrite prefix_length,Nat.sub_0_r,Nat.add_0_r,Nat.min_assoc,Nat.min_id;reflexivity.
Qed.
Theorem slot A default prior s lo hi p k:lo<=hi->
 ExportRoundsKeysFind.Ordered(ExportRoundsSegment.starts s)->List.length(ExportRoundsSegment.tabs s)<List.length(ExportRoundsSegment.starts s)->
 k<Nat.min 4096(hi-p*4096)->
 nth_error(ExportRoundsPageBuild.pageOf A default prior s lo hi p)k=Some(entry A default prior s lo(p*4096+k)).
Proof.
 intros Bounds Order Length K;rewrite page_values by assumption.
 replace(p*4096+k)with(p*4096+0+k)by lia;apply prefix_slot.
 rewrite prefix_length;lia.
Qed.
End ExportRoundsPageSlots.
Print Assumptions ExportRoundsPageSlots.length.
Print Assumptions ExportRoundsPageSlots.slot.
