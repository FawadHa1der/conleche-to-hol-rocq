(** Source-only successor, outside the frozen reset/graph firstcheck packet.
    Transport actual declaration decoding across the selective reset using
    the proved graph observations and concrete finite decoder completeness.
    This does not cover the later allocating header/value-guard calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import Syntax.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLArenaNameStores.
From ConLeche Require Import AguaLArenaNameMemorySyntax.
From ConLeche Require Import AguaLArenaUniverseListPhysical.
From ConLeche Require Import AguaLArenaExprObservation.
From ConLeche Require Import AguaLArenaExprDenotation.
From ConLeche Require Import AguaLArenaExprSyntax.
From ConLeche Require Import AguaLArenaExprMemoryReadback.
From ConLeche Require Import AguaLArenaFullExprMemory.
From ConLeche Require Import AguaLFrontFullMemoryExprTable.
From ConLeche Require Import AguaLFrontNameMeaning.
From ConLeche Require Import AguaLFrontParamPutValues.
From ConLeche Require Import AguaLFrontDeclRowMeaning.
From ConLeche Require Import AguaLIwReset.
From ConLeche Require Import AguaLIwResetGraph.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLArenaExprDenotation AguaLArenaExprSyntax
 AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory AguaLFrontFullMemoryExprTable AguaLFrontNameMeaning
 AguaLFrontParamPutValues AguaLFrontDeclRowMeaning AguaLIwReset.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLIwResetMeaning.
Local Opaque U W.
Theorem name names m handle value:NameStores names m->
 FrontNameMeaning m handle value->FrontNameMeaning(iwResetMemory m)handle value.
Proof.
 intros Names[fuel Read];exists fuel;rewrite(AguaLIwResetGraph.name_decoder names m fuel handle Names);exact Read.
Qed.
Theorem expression names levels lists graph m handle value:
 NameStores names m->UniverseListsObserved lists m->ExprObserved graph m->
 FullExpressionReadback levels m handle value->FullExpressionReadback levels(iwResetMemory m)handle value.
Proof.
 intros Names Lists Expressions[nf[lf[ef Read]]].
 pose proof(AguaLIwResetGraph.name_stores names m Names)as NamesAfter.
 pose proof(AguaLIwResetGraph.universe_graph lists m Lists)as ListsAfter.
 pose proof(AguaLIwResetGraph.expression_graph graph m Expressions)as ExpressionsAfter.
 pose proof(full_memory_expr_readback levels graph m nf lf ef handle value Expressions Read)as Meaning.
 pose proof(full_memory_expr_meaning_extend names levels lists lists graph graph m(iwResetMemory m)
  nf lf nf lf Names NamesAfter Lists ListsAfter ltac:(intros;assumption)ltac:(intros;assumption)
  (Nat.le_refl nf)(Nat.le_refl lf)handle value Meaning)as MeaningAfter.
 exists nf,lf,(exprDepth Syntax.Name Syntax.Level(syntaxToExpr value)).
 unfold denoteFullMemoryExpr;rewrite(expr_memory_readback _ _ _ _ _ graph _ ExpressionsAfter).
 apply syntax_expr_complete;[exact MeaningAfter|apply Nat.le_refl].
Qed.
Lemma parameters m base count:paramWords(iwResetMemory m)base count=paramWords m base count.
Proof.
 unfold paramWords;apply map_ext;intro index;unfold iwResetMemory;apply read_word_set64_other;discriminate.
Qed.
Theorem constant names levels lists graph m values cv:
 NameStores names m->UniverseListsObserved lists m->ExprObserved graph m->
 ConstantWordsMeaning levels m values cv->ConstantWordsMeaning levels(iwResetMemory m)values cv.
Proof.
 intros Names Lists Expressions[Name[Parameters Type]];split.
 - apply(name names m);assumption.
 - split.
   + rewrite parameters;induction Parameters;constructor;[apply(name names m);assumption|exact IHParameters].
   + exact(expression names levels lists graph m _ _ Names Lists Expressions Type).
Qed.
Theorem declaration names levels lists graph m values value:
 NameStores names m->UniverseListsObserved lists m->ExprObserved graph m->
 DeclarationWordsMeaning levels m values value->DeclarationWordsMeaning levels(iwResetMemory m)values value.
Proof.
 intros Names Lists Expressions[cv[term[Constant[Form Value]]]].
 exists cv,term;split;[exact(constant names levels lists graph m values cv Names Lists Expressions Constant)|].
 split;[exact Form|intro HasValue;apply(expression names levels lists graph m);try assumption;apply Value;exact HasValue].
Qed.
Lemma row m index:declarationRow(iwResetMemory m)index=declarationRow m index.
Proof.
 unfold declarationRow;apply map_ext;intro field;unfold iwResetMemory;apply read_word_set64_other;discriminate.
Qed.
Theorem declaration_row names levels lists graph m index value:
 NameStores names m->UniverseListsObserved lists m->ExprObserved graph m->
 DeclarationRowMeaning levels m index value->DeclarationRowMeaning levels(iwResetMemory m)index value.
Proof.
 intros Names Lists Expressions Meaning;unfold DeclarationRowMeaning in *;rewrite row.
 apply(declaration names levels lists graph m);assumption.
Qed.
End AguaLIwResetMeaning.
Print Assumptions AguaLIwResetMeaning.declaration_row.
