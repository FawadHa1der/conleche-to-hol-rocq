(** Exact prefix-rank accumulation and its source lookup specification. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysFind.
Import ListNotations ExportRoundsKeys.
Unset Implicit Arguments.
Module ExportRoundsRankStarts.
Fixpoint fuel steps(ks:list Keys)i a acc:=match steps with
 |0=>acc|S steps=>if i<?length ks then let next:=a+count(nth i ks default)in
   fuel steps ks(S i)next(acc++[next])else acc end.
Definition go ks i a acc:=fuel(length ks-i)ks i a acc.
Definition starts ks base:=go ks 0 base[base].
Fixpoint spec ks base i:=match i with 0=>base|S i=>spec ks base i+count(nth i ks default)end.
Lemma irrelevant steps1:forall steps2 ks i a acc,length ks-i<=steps1->length ks-i<=steps2->
 fuel steps1 ks i a acc=fuel steps2 ks i a acc.
Proof.
 induction steps1 as[|steps1 IH];intros steps2 ks i a acc Enough1 Enough2.
 - destruct steps2;[reflexivity|];cbn[fuel];assert(Stop:(i<?length ks)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct steps2.
   + cbn[fuel];assert(Stop:(i<?length ks)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[fuel];destruct(i<?length ks)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;apply IH;lia.
Qed.
Theorem source ks i a acc:go ks i a acc=
 if i<?length ks then let next:=a+count(nth i ks default)in go ks(S i)next(acc++[next])else acc.
Proof.
 unfold go at 1;rewrite(irrelevant(length ks-i)(S(length ks-i))ks i a acc)by lia;cbn[fuel].
 destruct(i<?length ks)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;apply irrelevant;lia.
Qed.
Lemma fuel_spec steps:forall ks base i a acc,i<=length ks->length ks-i<=steps->length acc=S i->a=spec ks base i->
 (forall j,j<=i->nth j acc 0=spec ks base j)->
 length(fuel steps ks i a acc)=S(length ks)/\forall j,j<=length ks->nth j(fuel steps ks i a acc)0=spec ks base j.
Proof.
 induction steps as[|steps IH];intros ks base i a acc Bound Enough Size Current Entries.
 - cbn[fuel];assert(i=length ks)by lia;subst i;auto.
 - cbn[fuel];destruct(i<?length ks)eqn:Advance.
   2:{apply Nat.ltb_ge in Advance;assert(i=length ks)by lia;subst i;auto. }
   apply Nat.ltb_lt in Advance;apply IH;try lia.
   + rewrite length_app;cbn[length];lia.
   + cbn[spec];rewrite Current;reflexivity.
   + intros j J;destruct(Nat.lt_ge_cases j(length acc)).
     * rewrite app_nth1 by assumption;apply Entries;lia.
     * assert(j=length acc)by lia;subst j;rewrite nth_middle,Size;cbn[spec];rewrite Current;reflexivity.
Qed.
Theorem correct ks base:length(starts ks base)=S(length ks)/\
 forall j,j<=length ks->nth j(starts ks base)0=spec ks base j.
Proof.
 unfold starts,go;apply fuel_spec;try lia;try reflexivity.
 intros j J;assert(j=0)by lia;subst j;reflexivity.
Qed.
Theorem mono ks base a b:a<=b->spec ks base a<=spec ks base b.
Proof. intro Bound;induction Bound;[lia|cbn[spec];lia]. Qed.
Theorem ordered ks base:ExportRoundsKeysFind.Ordered(starts ks base).
Proof.
 pose proof(correct ks base)as[Length Entry];intros a b Before Bound.
 rewrite !Entry by lia;apply mono;exact Before.
Qed.
End ExportRoundsRankStarts.
Print Assumptions ExportRoundsRankStarts.source.
Print Assumptions ExportRoundsRankStarts.correct.
Print Assumptions ExportRoundsRankStarts.ordered.
