(** Source-exact segment monotonicity uses getD starts, including short arrays.
    No extra physical starts-array length premise is required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsSegment ExportRoundsSegmentLookup.
Import ListNotations ExportRoundsSegment.
Unset Implicit Arguments.
Module ExportRoundsSegmentMonotone.
Definition Mono A(s:Seg A):=forall c,c<length(tabs s)->nth c(starts s)0<=nth(S c)(starts s)0.
Theorem starts_le A(s:Seg A)a b:Mono A s->a<=b->b<=length(tabs s)->nth a(starts s)0<=nth b(starts s)0.
Proof.
 intros Mono Before;induction Before;intro Bound;[lia|].
 pose proof(IHBefore ltac:(lia))as Previous;pose proof(Mono m ltac:(lia));lia.
Qed.
Theorem slow_holds A(s:Seg A)c j:Mono A s->c<length(tabs s)->holds A s c j=true->getSlow A s j=atC A s c j.
Proof.
 intros Mono Bound Here;unfold getSlow,slowGo;apply ExportRoundsSegmentLookup.slow_at;try lia;[|exact Here].
 intros i Before;unfold holds in *;apply Bool.andb_true_iff in Here as[Low High];apply Nat.leb_le in Low.
 assert(Stop:(j<?nth(S i)(starts s)0)=false).
 {apply Nat.ltb_ge;pose proof(starts_le A s(S i)c Mono ltac:(lia)ltac:(lia));lia. }
 rewrite Stop;apply Bool.andb_false_r.
Qed.
Theorem get_eq A(s:Seg A)j:Mono A s->get A s j=getSlow A s j.
Proof.
 intro Mono;unfold get;set(c:=findGo(starts s)j 0(length(tabs s))).
 destruct((c<?length(tabs s))&&holds A s c j)eqn:Hit;[|reflexivity].
 apply Bool.andb_true_iff in Hit as[Bound Here];apply Nat.ltb_lt in Bound;symmetry;apply slow_holds;assumption.
Qed.
Theorem get_holds A(s:Seg A)c j:Mono A s->c<length(tabs s)->holds A s c j=true->get A s j=atC A s c j.
Proof. intros;rewrite get_eq by assumption;apply slow_holds;assumption. Qed.
Theorem unique A(s:Seg A)a b j:Mono A s->a<length(tabs s)->b<length(tabs s)->
 holds A s a j=true->holds A s b j=true->a=b.
Proof.
 intros Mono ARange BRange AHold BHold;unfold holds in *.
 apply Bool.andb_true_iff in AHold as[AL AH];apply Bool.andb_true_iff in BHold as[BL BH].
 apply Nat.leb_le in AL,BL;apply Nat.ltb_lt in AH,BH.
 destruct(Nat.lt_trichotomy a b)as[Before|[Equal|After]];[|exact Equal|].
 - pose proof(starts_le A s(S a)b Mono ltac:(lia)ltac:(lia));lia.
 - pose proof(starts_le A s(S b)a Mono ltac:(lia)ltac:(lia));lia.
Qed.
Lemma exists_fuel A(s:Seg A)j steps:forall c,c+steps=length(tabs s)->nth c(starts s)0<=j->
 j<nth(length(tabs s))(starts s)0->exists k,k<length(tabs s)/\holds A s k j=true.
Proof.
 induction steps as[|steps IH];intros c Remaining Low High.
 - assert(c=length(tabs s))by lia;subst c;lia.
 - destruct(j<?nth(S c)(starts s)0)eqn:Here.
   + exists c;split;[lia|unfold holds;rewrite Here;apply Bool.andb_true_iff;split;[apply Nat.leb_le;exact Low|reflexivity]].
   + apply Nat.ltb_ge in Here;apply(IH(S c));lia.
Qed.
Theorem exists_holds A(s:Seg A)j:nth 0(starts s)0<=j->j<nth(length(tabs s))(starts s)0->
 exists c,c<length(tabs s)/\holds A s c j=true.
Proof. intros;apply exists_fuel with(steps:=length(tabs s))(c:=0);auto. Qed.
End ExportRoundsSegmentMonotone.
Print Assumptions ExportRoundsSegmentMonotone.get_holds.
Print Assumptions ExportRoundsSegmentMonotone.unique.
Print Assumptions ExportRoundsSegmentMonotone.exists_holds.
