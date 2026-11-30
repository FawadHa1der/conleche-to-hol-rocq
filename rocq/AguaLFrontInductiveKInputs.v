(** Expected-K reads are derived from the actual type, expression, and
    ordered constructor vectors, retaining their exact parsed bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveExprVector AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeStored AguaLFrontInductiveIdVector
 AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorStored AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderMemory
 AguaLFrontInductiveOrderListings AguaLFrontInductiveMapSource AguaLFrontInductiveCtorCheckArithmetic.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveExprVector AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeStored AguaLFrontInductiveIdVector
 AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorStored AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderMemory
 AguaLFrontInductiveOrderListings AguaLFrontInductiveMapSource AguaLFrontInductiveCtorCheckArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveKInputs.
Record KInputs levels m typeBase count exprBase output(tys:list Syntax.Expr)(listed:list(list Syntax.Name))(ctors:list IndCtorRec):Prop:={
 k_type_count:count=W(Z.of_nat(List.length tys));
 k_type_bound:Z.of_nat(List.length tys)<wordModulus;
 k_listed_count:List.length listed=List.length tys;
 k_ctor_count:List.length ctors=List.length(List.concat listed);
 k_first_list:forall head rest,listed=head::rest->
  readWord m(tier0 70)(add typeBase(W 4))=W(Z.of_nat(List.length head))/\Z.of_nat(List.length head)<wordModulus;
 k_expressions:ExprVector levels m exprBase tys;
 k_first_ctor:forall head rest,ctors=head::rest->CtorStored m(readWord m(tier0 71)output)head
}.
Theorem expected_k_inputs levels m typeBase exprBase output records tys listed ctorBase allCtors pointers ctors:
 TypeVector m typeBase records->ExprVector levels m exprBase tys->List.length tys=List.length records->
 Forall2(fun record values=>List.length(typeCtors record)=List.length values)records listed->
 CtorVector m ctorBase allCtors->Forall2(CtorPointer ctorBase allCtors)pointers ctors->OrderPrefix m output pointers->
 List.length pointers=List.length(List.concat listed)->Z.of_nat(List.length records)<wordModulus->
 KInputs levels m typeBase(W(Z.of_nat(List.length records)))exprBase output tys listed ctors.
Proof.
 intros Types Exprs TypeCount Listed Ctors Pointers Prefix Count Bound.
 assert(ListedCount:List.length records=List.length listed)by(exact(paired_length _ _ _ Listed)).
 constructor.
 - rewrite TypeCount;reflexivity.
 - rewrite TypeCount;exact Bound.
 - lia.
 - rewrite <-(paired_length _ _ _ Pointers);exact Count.
 - intros head rest First;subst listed.
   destruct(paired_right_nth _ _ _ Listed 0 head eq_refl)as[record[Record Length]].
   destruct(Types 0%nat record Record)as[Owned Stored].
   assert(Address:typeAddress typeBase 0=typeBase)by(change(W(U typeBase+0)=typeBase);rewrite Z.add_0_r;apply W_U).
   rewrite Address in Stored;specialize(Stored 1%nat ltac:(lia));cbn[TypeFieldStored typeFieldValue typeFieldOffset]in Stored.
   destruct Stored as[pointer[At[Size Vector]]];rewrite <-Length;split;[exact Size|exact(proj1 Vector)].
 - exact Exprs.
 - intros head rest First;subst ctors.
   pose proof(ordered_record_at m output ctorBase allCtors pointers(head::rest)0 head Ctors Prefix Pointers eq_refl)as[Owned Stored].
   cbn[Z.of_nat]in Stored;rewrite add_zero in Stored;exact Stored.
Qed.
Theorem singleton_length{A}(items:list A):List.length items=1%nat->exists item,items=[item].
Proof. destruct items as[|a[|b rest]];cbn[List.length];intro Length;try discriminate;exists a;reflexivity. Qed.
Theorem k_expected_not_single_type tys listed ctors:
 List.length tys<>1%nat->ExportC.kExpected tys listed ctors=Some false.
Proof. intro Length;destruct tys as[|ty[|other rest]];[reflexivity|exfalso;apply Length;reflexivity|reflexivity]. Qed.
Theorem k_expected_not_single_ctor ty names ctors:
 List.length names<>1%nat->ExportC.kExpected[ty][names]ctors=Some false.
Proof. intro Length;destruct names as[|name[|other rest]];[reflexivity|exfalso;apply Length;reflexivity|reflexivity]. Qed.
Theorem expected_k_count_one n:
 Z.of_nat n<wordModulus->eqb(W(Z.of_nat n))(W 1)=true->n=1%nat.
Proof. intros Bound Equal;apply eqb_spec in Equal;apply(natural_words_equal n 1 Bound);[unfold wordModulus;lia|exact Equal]. Qed.
Theorem expected_k_count_not_one n:
 eqb(W(Z.of_nat n))(W 1)=false->n<>1%nat.
Proof. intros Different Same;subst n;rewrite eqb_refl in Different;discriminate Different. Qed.
End AguaLFrontInductiveKInputs.
Print Assumptions AguaLFrontInductiveKInputs.expected_k_inputs.
