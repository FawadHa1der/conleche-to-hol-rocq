(** The position selected by reverse lookup is exactly the constructor chosen
    by ExportC's duplicate-overwriting map interpretation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportC.
Import ListNotations Syntax ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontInductiveConstructorSearch.
Lemma name_eqb_symmetric a b:Name_eqb a b=Name_eqb b a.
Proof.
 destruct(Name_eqb a b)eqn:Same;[apply Name_eqb_eq in Same;subst;rewrite Name_eqb_refl;reflexivity|].
 apply Name_eqb_neq in Same;symmetry;apply Name_eqb_neq;congruence.
Qed.
Fixpoint sourceLastIndex target names:=match names with
 |[]=>None
 |name::rest=>match sourceLastIndex target rest with
   |Some index=>Some(S index)
   |None=>if Name_eqb name target then Some 0 else None end end.
Theorem source_index_bound target names index:sourceLastIndex target names=Some index->index<length names.
Proof.
 revert index;induction names as[|name rest IH];intros index Found;[discriminate|].
 cbn[sourceLastIndex]in Found;destruct(sourceLastIndex target rest)as[chosen|]eqn:Tail.
 - injection Found as <-;cbn[length];pose proof(IH chosen eq_refl);lia.
 - destruct(Name_eqb name target);[injection Found as <-;cbn[length];lia|discriminate].
Qed.
Theorem source_index_snoc target names name:sourceLastIndex target(names++[name])=
 if Name_eqb name target then Some(length names)else sourceLastIndex target names.
Proof.
 induction names as[|first rest IH];cbn[sourceLastIndex app length];[destruct(Name_eqb name target);reflexivity|].
 rewrite IH;destruct(Name_eqb name target);[reflexivity|destruct(sourceLastIndex target rest);reflexivity].
Qed.
Definition selected{A:Type} index(records:list A):=match index with None=>None|Some i=>nth_error records i end.
Theorem source_constructor target names records:length names=length records->
 ExportC.findLastCtor target names records=selected(sourceLastIndex target names)records.
Proof.
 revert records;induction names as[|name rest IH];intros records Length;destruct records as[|record records];try discriminate;[reflexivity|].
 cbn[length]in Length;injection Length as Length.
 cbn[ExportC.findLastCtor sourceLastIndex];rewrite(IH records Length).
 destruct(sourceLastIndex target rest)as[index|]eqn:Found;cbn[selected].
 - destruct(nth_error records index)as[value|]eqn:Read;[cbn[nth_error];rewrite Read;reflexivity|].
   pose proof(source_index_bound target rest index Found)as Bound.
   apply nth_error_None in Read;lia.
 - rewrite(name_eqb_symmetric name target);destruct(Name_eqb target name);reflexivity.
Qed.
End AguaLFrontInductiveConstructorSearch.
Print Assumptions AguaLFrontInductiveConstructorSearch.source_constructor.
