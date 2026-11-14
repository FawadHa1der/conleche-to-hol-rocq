(** Exact first-round lookup, including unknown dependencies and anomalies. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsKeys ExportRoundsChunkTable.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsZeroLookup.
Inductive WT:=NoTable|NameTable|LevelTable|ExprTable.
Inductive Miss:=Defer(c k:nat)(table:WT)|Fail.
Definition unknown:=Defer 0 0 NoTable.
Definition empty{A}(xs:list A):=match xs with []=>true|_=>false end.
Definition r0Look A(default:A)(pg:ExportRoundsPages.Pages A)c0 c table(d:list A)late first ids bound j:(Miss+A)%type:=
 if j<?c0 then match ExportRoundsPages.get A pg j with Some v=>inr v|None=>inl Fail end
 else if length d=?0 then inl unknown
 else if j<?bound then if first<=?j then
  let k:=if empty ids then j-first else ExportRoundsKeys.keysFind ids j 0(length ids)in
  if k<?length d then if empty ids||(nth k ids 0=?j)then
   if ExportRoundsChunkTable.byteN late k=?1 then inl(Defer c k table)else inr(nth k d default)
   else inl Fail else inl Fail
 else inl unknown else inl Fail.
Theorem ok A default pg c0 c table d late first ids bound j v:
 r0Look A default pg c0 c table d late first ids bound j=inr v->
 (j<c0/\ExportRoundsPages.get A pg j=Some v)\/
 (length d<>0/\j<bound/\exists k,nth_error d k=Some v/\ExportRoundsChunkTable.byteN late k<>1/\
  ExportRoundsKeys.keyOf(ExportRoundsKeys.mkKeys first(length d)ids)k=j).
Proof.
 unfold r0Look;destruct(j<?c0)eqn:Prior.
 - apply Nat.ltb_lt in Prior;destruct(ExportRoundsPages.get A pg j)eqn:Found;[|discriminate].
   intro Result;inversion Result;left;auto.
 - destruct(length d=?0)eqn:Nonempty;[discriminate|];apply Nat.eqb_neq in Nonempty.
   destruct(j<?bound)eqn:Before;[|discriminate];apply Nat.ltb_lt in Before.
   destruct(first<=?j)eqn:First;[|discriminate];apply Nat.leb_le in First.
   set(k:=if empty ids then j-first else ExportRoundsKeys.keysFind ids j 0(length ids))in *.
   destruct(k<?length d)eqn:Inside;[|discriminate];apply Nat.ltb_lt in Inside.
   destruct(empty ids||(nth k ids 0=?j))eqn:Key;[|discriminate].
   destruct(ExportRoundsChunkTable.byteN late k=?1)eqn:Late;[discriminate|];apply Nat.eqb_neq in Late.
   intro Result;inversion Result;subst v;right;split;[exact Nonempty|split;[exact Before|]].
   exists k;split;[apply nth_error_nth';exact Inside|split;[exact Late|]].
   destruct ids as[|x xs];cbn[empty]in Key,k;unfold ExportRoundsKeys.keyOf;cbn[ExportRoundsKeys.ids ExportRoundsKeys.first].
   + unfold k;lia.
   + apply Nat.eqb_eq;exact Key.
Qed.
Theorem default_irrelevant A left right pg c0 c table d late first ids bound j:
 r0Look A left pg c0 c table d late first ids bound j=r0Look A right pg c0 c table d late first ids bound j.
Proof.
 unfold r0Look;destruct(j<?c0);[reflexivity|];destruct(length d=?0);[reflexivity|].
 destruct(j<?bound);[|reflexivity];destruct(first<=?j);[|reflexivity].
 destruct((if empty ids then j-first else ExportRoundsKeys.keysFind ids j 0(length ids))<?length d)eqn:Bound;[|reflexivity].
 apply Nat.ltb_lt in Bound;rewrite(nth_indep d left right Bound);reflexivity.
Qed.
End ExportRoundsZeroLookup.
Print Assumptions ExportRoundsZeroLookup.ok.
Print Assumptions ExportRoundsZeroLookup.default_irrelevant.
