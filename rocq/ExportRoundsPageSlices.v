(** Exact source page-range loops and per-owner page slices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsSegment ExportRoundsByRank ExportRoundsPageBuild.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPageSlices.
Definition pagesFrom lo:=lo/4096.
Definition pagesCount lo hi:=(hi+4095)/4096-lo/4096.
Definition slice p0 count owners owner:=(p0+owner*count/owners,p0+S owner*count/owners).
Fixpoint rangeFuel A(f:nat->A)steps p bound acc:=match steps with
 |0=>acc|S steps=>if p<?bound then rangeFuel A f steps(S p)bound(acc++[f p])else acc end.
Definition rangeGo A f p bound acc:=rangeFuel A f(bound-p)p bound acc.
Definition pagesSlice A default prior s lo hi a b:=rangeGo _ (ExportRoundsPageBuild.pageOf A default prior s lo hi)a b[].
Definition finSlice A default(prior:ExportRoundsPages.Pages A)(s:ExportRoundsSegment.Seg A)owners owner:=
 let hi:=ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)in
 let ab:=slice(pagesFrom(ExportRoundsPages.count prior))(pagesCount(ExportRoundsPages.count prior)hi)owners owner in
 pagesSlice A default prior(ExportRoundsByRank.byRank A s(ExportRoundsPages.count prior))(ExportRoundsPages.count prior)hi(fst ab)(snd ab).
Lemma fuel_spec A(f:nat->A)steps:forall p bound acc,bound-p<=steps->
 rangeFuel A f steps p bound acc=acc++map f(seq p(bound-p)).
Proof.
 induction steps as[|steps IH];intros p bound acc Enough.
 - assert(bound-p=0)by lia;rewrite H;cbn[rangeFuel seq map];rewrite app_nil_r;reflexivity.
 - cbn[rangeFuel];destruct(p<?bound)eqn:Advance.
   + apply Nat.ltb_lt in Advance;rewrite IH by lia.
     replace(bound-p)with(S(bound-S p))by lia;cbn[seq map];rewrite<-app_assoc;reflexivity.
   + apply Nat.ltb_ge in Advance;assert(bound-p=0)by lia;rewrite H;cbn[seq map];rewrite app_nil_r;reflexivity.
Qed.
Theorem range_spec A f p bound acc:rangeGo A f p bound acc=acc++map f(seq p(bound-p)).
Proof. apply fuel_spec;lia. Qed.
Theorem source A f p bound acc:rangeGo A f p bound acc=
 if p<?bound then rangeGo A f(S p)bound(acc++[f p])else acc.
Proof.
 rewrite range_spec;destruct(p<?bound)eqn:Advance.
 - apply Nat.ltb_lt in Advance;rewrite range_spec;replace(bound-p)with(S(bound-S p))by lia.
   cbn[seq map];rewrite<-app_assoc;reflexivity.
 - apply Nat.ltb_ge in Advance;assert(bound-p=0)by lia;rewrite H;cbn[seq map];rewrite app_nil_r;reflexivity.
Qed.
Theorem specification A default prior s lo hi a b:
 pagesSlice A default prior s lo hi a b=map(ExportRoundsPageBuild.pageOf A default prior s lo hi)(seq a(b-a)).
Proof. unfold pagesSlice;rewrite range_spec;reflexivity. Qed.
Lemma seq_error n:forall p k,k<n->nth_error(seq p n)k=Some(p+k).
Proof.
 induction n as[|n IH];intros p[|k]Bound;try lia;cbn[seq nth_error].
 - rewrite Nat.add_0_r;reflexivity.
 - rewrite IH by lia;f_equal;lia.
Qed.
Theorem size A default prior s lo hi a b:length(pagesSlice A default prior s lo hi a b)=b-a.
Proof. rewrite specification,length_map,length_seq;reflexivity. Qed.
Theorem slot A default prior s lo hi a b k:k<b-a->
 nth_error(pagesSlice A default prior s lo hi a b)k=Some(ExportRoundsPageBuild.pageOf A default prior s lo hi(a+k)).
Proof. intro Bound;rewrite specification,nth_error_map,seq_error by assumption;reflexivity. Qed.
End ExportRoundsPageSlices.
Print Assumptions ExportRoundsPageSlices.source.
Print Assumptions ExportRoundsPageSlices.slot.
