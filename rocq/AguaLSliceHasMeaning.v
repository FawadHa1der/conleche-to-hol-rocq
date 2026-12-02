(** The successful physical slice_has trace computes source name membership.
    The cursor is the actual unsigned machine word; no scan oracle is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontPersistentNameEquality AguaLPinVectorMeaning AguaLSliceHasTrace
 AguaLFrontInductiveDuplicateSource.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLPinVectorMeaning AguaLSliceHasTrace AguaLFrontInductiveDuplicateSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLSliceHasMeaning.
Local Opaque U W add readWord eqb Syntax.Name_eqb.
Lemma cursor_word position:position=W(Z.of_nat(Z.to_nat(U position))).
Proof. rewrite Z2Nat.id by(pose proof(U_range position);lia);symmetry;apply W_U. Qed.
Lemma cursor_next position count:U position<U count->
 Z.to_nat(U(add position(W 1)))=Datatypes.S(Z.to_nat(U position)).
Proof.
 intro Within;pose proof(U_range position)as Position;pose proof(U_range count)as Count.
 assert(Next:U(add position(W 1))=U position+1).
 { rewrite add_unsigned;replace(U(W 1))with 1 by(vm_compute;reflexivity).
   apply Z.mod_small;lia. }
 rewrite Next;apply Nat2Z.inj;rewrite Nat2Z.inj_succ,!Z2Nat.id by lia;lia.
Qed.
Lemma current graph m base count query position names name:
 NameStores graph m->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamedVector m base names->FrontNameMeaning m query name->
 U count=Z.of_nat(List.length names)->U position<U count->
 exists selected,nth_error names(Z.to_nat(U position))=Some selected/\
 eqb(readWord m(tier0 200)(add base position))query=Syntax.Name_eqb selected name.
Proof.
 intros Stores Closed Vector Query Count Within.
 assert(Bound:(Z.to_nat(U position)<List.length names)%nat).
 { apply Nat2Z.inj_lt;rewrite Z2Nat.id by(pose proof(U_range position);lia);lia. }
 destruct(nth_error names(Z.to_nat(U position)))as[selected|]eqn:Found.
 - exists selected;split;[reflexivity|].
   rewrite(cursor_word position).
   exact(AguaLFrontPersistentNameEquality.comparison graph m _ query selected name
    Stores Closed(Vector _ _ Found)Query).
 - apply nth_error_None in Found;lia.
Qed.
Theorem source_membership graph base count query position m answer names name:
 HasRun base count query position m answer->
 NameStores graph m->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamedVector m base names->FrontNameMeaning m query name->
 U count=Z.of_nat(List.length names)->
 answer=if namesMemberFrom name names(Z.to_nat(U position))then W 1 else W 0.
Proof.
 intro Trace;induction Trace as[position m Done|position m Within Equal|
  position m answer Within Unequal Trace IH];intros Stores Closed Vector Query Count.
 - rewrite(names_member_empty name names(Z.to_nat(U position)));[reflexivity|].
   apply Nat2Z.inj_le;rewrite Z2Nat.id by(pose proof(U_range position);lia);lia.
 - destruct(current graph m base count query position names name Stores Closed Vector Query Count Within)
    as[selected[Found Comparison]].
   rewrite(names_member_current name names(Z.to_nat(U position))selected Found),<-Comparison,Equal;reflexivity.
 - destruct(current graph m base count query position names name Stores Closed Vector Query Count Within)
    as[selected[Found Comparison]].
   rewrite(names_member_current name names(Z.to_nat(U position))selected Found),<-Comparison,Unequal.
   cbn[orb];rewrite(IH Stores Closed Vector Query Count),(cursor_next position count Within);reflexivity.
Qed.
Theorem execution graph p fuel selfName base count query s values final names name:
 lookup p selfName=Some(exactSlice selfName)->
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamedVector(heap s)base names->FrontNameMeaning(heap s)query name->
 U count=Z.of_nat(List.length names)->
 invoke p(exec p fuel)selfName[base;count;query;W 0]s=Ok(values,final)->
 final=s/\values=[if Syntax.Name_mem name names then W 1 else W 0].
Proof.
 intros Lookup Stores Closed Vector Query Count Run.
 destruct(AguaLSliceHasTrace.execution p fuel selfName base count query(W 0)s values final Lookup Run)
  as[Final[answer[Values Trace]]].
 pose proof(source_membership graph base count query(W 0)(heap s)answer names name
  Trace Stores Closed Vector Query Count)as Meaning.
 change(answer=if Syntax.Name_mem name names then W 1 else W 0)in Meaning.
 split;[exact Final|rewrite Values,Meaning;reflexivity].
Qed.
End AguaLSliceHasMeaning.
Print Assumptions AguaLSliceHasMeaning.execution.
