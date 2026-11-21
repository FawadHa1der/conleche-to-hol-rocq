(** Executed increasing indexed reads consume an exact contiguous source
    interval. A distinct source list cannot yield a repeated element. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module SourceArrayReadRange.
Section Values.
Context(A:Type).
Variable source:list A.
Inductive Reads:nat->list A->nat->Prop:=
 |done:forall index,Reads index[]index
 |more:forall index value rest finish,nth_error source index=Some value->
   Reads(S index)rest finish->Reads index(value::rest)finish.
Theorem length start values finish:Reads start values finish->finish=start+List.length values.
Proof. intro Run;induction Run;cbn[List.length];lia. Qed.
Lemma skip_head(xs:list A):forall index value,nth_error xs index=Some value->
 skipn index xs=value::skipn(S index)xs.
Proof.
 induction xs as[|x rest IH];intros[|index]value At;try discriminate.
 - cbn[nth_error]in At;injection At as Equal;subst value;reflexivity.
 - cbn[skipn];apply IH;exact At.
Qed.
Theorem exact start values finish:Reads start values finish->
 values=firstn(finish-start)(skipn start source).
Proof.
 intro Run;induction Run as[index|index value rest finish At Tail IH].
 - rewrite Nat.sub_diag;reflexivity.
 - pose proof(length(S index)rest finish Tail)as Size.
   replace(finish-index)with(S(finish-S index))by lia.
   rewrite(skip_head source index value At);cbn[firstn];f_equal;exact IH.
Qed.
Lemma prefix_included(xs:list A):forall n value,In value(firstn n xs)->In value xs.
Proof.
 induction xs as[|x rest IH];intros[|n]value Member;cbn[firstn In]in Member|-*;try contradiction.
 destruct Member as[Equal|Member];[left;exact Equal|right;eapply IH;exact Member].
Qed.
Lemma prefix_unique(xs:list A):NoDup xs->forall n,NoDup(firstn n xs).
Proof.
 intro Unique;induction Unique as[|x rest Fresh Unique IH];intros[|n];cbn[firstn];try constructor.
 - intro Member;apply Fresh;eapply prefix_included;exact Member.
 - apply IH.
Qed.
Lemma suffix_unique(xs:list A):NoDup xs->forall n,NoDup(skipn n xs).
Proof.
 intro Unique;induction Unique as[|x rest Fresh Unique IH];intros[|n];cbn[skipn];try constructor;assumption||apply IH.
Qed.
Theorem distinct start values finish:NoDup source->Reads start values finish->NoDup values.
Proof. intros Unique Run;rewrite(exact start values finish Run);apply prefix_unique,suffix_unique;exact Unique. Qed.
Lemma prefix_grows(xs:list A):forall n,incl(firstn n xs)(firstn(S n)xs).
Proof.
 induction xs as[|x rest IH];intros[|n]value Member;cbn[firstn In]in Member|-*;try contradiction.
 destruct Member as[Equal|Member];[left;exact Equal|right;apply IH;exact Member].
Qed.
Lemma prefix_read(xs:list A):forall n value,nth_error xs n=Some value->In value(firstn(S n)xs).
Proof.
 induction xs as[|x rest IH];intros[|n]value At;try discriminate.
 - cbn[nth_error]in At;injection At as Equal;subst value;left;reflexivity.
 - right;apply IH;exact At.
Qed.
Lemma prefix_fresh(xs:list A):NoDup xs->forall n value,nth_error xs n=Some value->~In value(firstn n xs).
Proof.
 intro Unique;induction Unique as[|x rest Fresh Unique IH];intros[|n]value At Member;try discriminate;try contradiction.
 cbn[firstn In]in Member;destruct Member as[Equal|Member].
 - subst value;apply Fresh;apply nth_error_In with(n:=n);exact At.
 - exact(IH n value At Member).
Qed.
End Values.
End SourceArrayReadRange.
Print Assumptions SourceArrayReadRange.distinct.
