(** Exact later-round lookup, including dense inline, prior and earlier-chunk paths. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsKeys ExportRoundsKeysRep ExportRoundsChunkTable
 ExportRoundsSegment ExportRoundsZeroLookup.
Import ListNotations ExportRoundsKeys ExportRoundsChunkTable ExportRoundsZeroLookup.
Unset Implicit Arguments.
Module ExportRoundsLaterLookup.
Definition ctrOf lo K k:=if k=?0 then lo else keyOf K(k-1)+1.
Definition rawLk A(seg:ExportRoundsSegment.Seg A)c lo K d0 late ls lv ld t j:(Miss+A)%type:=
 if lo<=?j then match idx K j with
 |Some k=>match slotGet A d0 late ls lv ld k with Some x=>inr x|None=>inl(Defer c k t)end
 |None=>inl Fail end else
 let e:=ExportRoundsSegment.findGo(ExportRoundsSegment.starts seg)j 0 c in
 if(e<?c)&&(nth e(ExportRoundsSegment.starts seg)0<=?j)&&(j<?nth(S e)(ExportRoundsSegment.starts seg)0)then
 match nth_error(ExportRoundsSegment.keys seg)e with
 |Some K'=>match idx K' j with
   |Some k=>match ExportRoundsSegment.getAt A seg e k with Some x=>inr x|None=>inl(Defer e k t)end
   |None=>inl Fail end
 |None=>inl Fail end else inl Fail.
Definition rLk A(pg:ExportRoundsPages.Pages A)(seg:ExportRoundsSegment.Seg A)c0 c lo K d0 late ls lv ld t b j:(Miss+A)%type:=
 if j<?b then
  if empty(ids K)&&(first K<=?j)&&(j-first K<?length d0)then
   match slotGet A d0 late ls lv ld(j-first K)with Some x=>inr x|None=>inl(Defer c(j-first K)t)end
  else if j<?c0 then match ExportRoundsPages.get A pg j with Some x=>inr x|None=>inl Fail end
  else rawLk A seg c lo K d0 late ls lv ld t j
 else inl Fail.
Theorem raw_good A(Valid:nat->A->Prop)seg c lo K d0 late ls lv ld t j v:
 (forall k w,slotGet A d0 late ls lv ld k=Some w->Valid(keyOf K k)w)->
 (forall e k w,e<c->ExportRoundsSegment.getAt A seg e k=Some w->
   exists K',nth_error(ExportRoundsSegment.keys seg)e=Some K'/\Valid(keyOf K' k)w)->
 rawLk A seg c lo K d0 late ls lv ld t j=inr v->Valid j v.
Proof.
 intros Own Earlier;unfold rawLk;destruct(lo<=?j).
 - destruct(idx K j)as[k|]eqn:Key;[|discriminate].
   destruct(slotGet A d0 late ls lv ld k)as[w|]eqn:Value;[|discriminate].
   intro Equal;inversion Equal;subst w;specialize(Own k v Value).
   rewrite(proj2(ExportRoundsKeysRep.idx_sound K j k Key))in Own;exact Own.
 - set(e:=ExportRoundsSegment.findGo(ExportRoundsSegment.starts seg)j 0 c).
   destruct((e<?c)&&(nth e(ExportRoundsSegment.starts seg)0<=?j)&&(j<?nth(S e)(ExportRoundsSegment.starts seg)0))eqn:Range;[|discriminate].
   apply Bool.andb_true_iff in Range as[Range Upper];apply Bool.andb_true_iff in Range as[Before Lower];apply Nat.ltb_lt in Before.
   destruct(nth_error(ExportRoundsSegment.keys seg)e)as[K'|]eqn:Keys;[|discriminate].
   destruct(idx K' j)as[k|]eqn:Key;[|discriminate].
   destruct(ExportRoundsSegment.getAt A seg e k)as[w|]eqn:Value;[|discriminate].
   intro Equal;inversion Equal;subst w;destruct(Earlier e k v Before Value)as[K''[Same Good]].
   rewrite Keys in Same;inversion Same;subst K'';rewrite(proj2(ExportRoundsKeysRep.idx_sound K' j k Key))in Good;exact Good.
Qed.
Theorem good A(Valid:nat->A->Prop)pg seg c0 c lo K d0 late ls lv ld t b j v:
 (forall j w,j<c0->ExportRoundsPages.get A pg j=Some w->Valid j w)->
 (forall k w,slotGet A d0 late ls lv ld k=Some w->Valid(keyOf K k)w)->
 (forall e k w,e<c->ExportRoundsSegment.getAt A seg e k=Some w->
   exists K',nth_error(ExportRoundsSegment.keys seg)e=Some K'/\Valid(keyOf K' k)w)->
 rLk A pg seg c0 c lo K d0 late ls lv ld t b j=inr v->Valid j v/\j<b.
Proof.
 intros Prior Own Earlier;unfold rLk;destruct(j<?b)eqn:Bound;[|discriminate];apply Nat.ltb_lt in Bound.
 destruct(empty(ids K)&&(first K<=?j)&&(j-first K<?length d0))eqn:Dense.
 - apply Bool.andb_true_iff in Dense as[Dense Inside];apply Bool.andb_true_iff in Dense as[Empty Lower];apply Nat.leb_le in Lower.
   destruct(slotGet A d0 late ls lv ld(j-first K))as[w|]eqn:Value;[|discriminate].
   intro Equal;inversion Equal;subst w;split;[|exact Bound].
   specialize(Own(j-first K)v Value);unfold keyOf in Own;destruct(ids K);[cbn in Own;replace(first K+(j-first K))with j in Own by lia;exact Own|discriminate].
 - destruct(j<?c0)eqn:Before.
   + apply Nat.ltb_lt in Before;destruct(ExportRoundsPages.get A pg j)as[w|]eqn:Value;[|discriminate].
     intro Equal;inversion Equal;subst w;split;[eapply Prior;eassumption|exact Bound].
   + intro Result;split;[eapply raw_good;eassumption|exact Bound].
Qed.
End ExportRoundsLaterLookup.
Print Assumptions ExportRoundsLaterLookup.good.
