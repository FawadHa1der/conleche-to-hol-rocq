(** The source list findSome used to specify finished-run lookup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module ExportFindSome.
Fixpoint find A B(f:A->option B)xs:=match xs with
 |[]=>None|x::xs=>match f x with Some y=>Some y|None=>find A B f xs end end.
Lemma none A B(f:A->option B)xs default:
 (forall k,k<length xs->f(nth k xs default)=None)->find A B f xs=None.
Proof.
 induction xs as[|x xs IH];intro All;[reflexivity|].
 pose proof(All 0 ltac:(cbn;lia))as Head;cbn[nth]in Head.
 cbn[find];rewrite Head;apply IH;intros k Bound.
 apply(All(S k));cbn;lia.
Qed.
Theorem unique A B(f:A->option B)xs c default:c<length xs->
 (forall k,k<length xs->k<>c->f(nth k xs default)=None)->find A B f xs=f(nth c xs default).
Proof.
 revert c;induction xs as[|x xs IH];intros[|c]Bound All;cbn[length]in Bound;try lia.
 - cbn[find nth];destruct(f x)eqn:Head;[reflexivity|].
   apply none with(default:=default);intros k Range;apply(All(S k));cbn;lia.
 - pose proof(All 0 ltac:(cbn;lia)ltac:(lia))as Head;cbn[nth]in Head.
   cbn[find nth];rewrite Head.
   apply IH;[lia|intros k Range Different;apply(All(S k));cbn;lia].
Qed.
Lemma append A B(f:A->option B)lhs rhs:find A B f(lhs++rhs)=
 match find A B f lhs with Some x=>Some x|None=>find A B f rhs end.
Proof. induction lhs;cbn[find app];[reflexivity|];destruct(f a);[reflexivity|exact IHlhs]. Qed.
End ExportFindSome.
Print Assumptions ExportFindSome.unique.
