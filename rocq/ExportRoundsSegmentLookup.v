(** Monotone starts make the checked segment hint agree with the serial walk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeysFind ExportRoundsSegment.
Import ListNotations ExportRoundsSegment.
Unset Implicit Arguments.
Module ExportRoundsSegmentLookup.
Lemma slow_at A fuel:forall(s:Seg A)j c target,length(tabs s)-c<=fuel->c<=target->target<length(tabs s)->
 (forall i,c<=i<target->holds A s i j=false)->holds A s target j=true->
 slowFuel A fuel s j c=atC A s target j.
Proof.
 induction fuel as[|fuel IH];intros s j c target Enough Range Bound Before Here;[lia|].
 cbn[slowFuel];assert(Inside:(c<?length(tabs s))=true)by(apply Nat.ltb_lt;lia);rewrite Inside.
 destruct(Nat.eq_dec c target)as[Equal|Different].
 - subst c;rewrite Here;reflexivity.
 - rewrite Before by lia;apply IH;try lia;[intros;apply Before;lia|exact Here].
Qed.
Theorem get_eq_slow A(s:Seg A)j:ExportRoundsKeysFind.Ordered(starts s)->length(tabs s)<length(starts s)->
 get A s j=getSlow A s j.
Proof.
 intros Order Length;unfold get;set(c:=findGo(starts s)j 0(length(tabs s))).
 destruct((c<?length(tabs s))&&holds A s c j)eqn:Hit;[|reflexivity].
 apply Bool.andb_true_iff in Hit as[Bound Here];apply Nat.ltb_lt in Bound.
 symmetry;unfold getSlow,slowGo;apply slow_at;try lia;[|exact Here].
 intros i Before;unfold holds in *;apply Bool.andb_true_iff in Here as[Low High];apply Nat.leb_le in Low.
 assert(Stop:(j<?nth(S i)(starts s)0)=false).
 {apply Nat.ltb_ge;pose proof(Order(S i)c ltac:(lia)ltac:(lia));lia. }
 rewrite Stop;apply Bool.andb_false_r.
Qed.
End ExportRoundsSegmentLookup.
Print Assumptions ExportRoundsSegmentLookup.get_eq_slow.
