(** Source-only successor. Connect the actual CI return to its concrete
    constant-value meaning: masked name/type handles and the copied EREC
    parameter vector are decoded in the actual final heap. The graph frame
    is derived from this call, not supplied by the caller. Later allocating
    installer calls still require genuine graph-extension semantics. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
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
From ConLeche Require Import AguaLFrontDeclPushGeometry.
From ConLeche Require Import AguaLFrontDeclRowMeaning.
From ConLeche Require Import AguaLDeclRowNames.
From ConLeche Require Import AguaLInstallNameMask.
From ConLeche Require Import AguaLInstallExprMask.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiWrites.
From ConLeche Require Import AguaLErecCiReadback.
From ConLeche Require Import AguaLErecStoredFields.
From ConLeche Require Import AguaLErecGraphFrame.
From ConLeche Require Import AguaLErecParameterWords.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLArenaNameMemorySyntax AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLArenaExprDenotation AguaLArenaExprSyntax AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory
 AguaLFrontFullMemoryExprTable AguaLFrontNameMeaning AguaLFrontParamPutValues
 AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning AguaLDeclRowNames AguaLDlpCopy
 AguaLErecAlloc AguaLErecInitializedPool AguaLErecCiCode AguaLErecCiWrites AguaLErecStoredFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecCiDenotation.
Definition ConstantRecordMeaning levels m pointer cv:=
 let fields:=recordWords m pointer 8 in
 FrontNameMeaning m(nth 1 fields(W 0))(cv_name cv)/\
 Forall2(FrontNameMeaning m)
  (recordWords m(nth 2 fields(W 0))(Z.to_nat(U(nth 3 fields(W 0)))))(cv_lparams cv)/\
 FullExpressionReadback levels m(nth 4 fields(W 0))(cv_type cv).
Local Opaque U W add mul readWord set64.
Lemma row_address index field:add(W(1+field))(mul(W 8)index)=declField index field.
Proof.
 unfold declField;rewrite <-decl_lookup_base;rewrite(X64CompilerBin.add_comm
  (add(W 1)(mul(W 8)index))(W field)),<-add_assoc.
 f_equal;apply U_injective;rewrite add_unsigned,!U_W.
 rewrite <-Z.add_mod by discriminate;f_equal;lia.
Qed.
Lemma row_words m index:declarationRow m index=
 [declWord m index 1;declWord m index 2;declWord m index 3;declWord m index 4;
  declWord m index 5;declWord m index 6;declWord m index 7;declWord m index 8].
Proof.
 transitivity(map(fun field=>declWord m index(1+Z.of_nat field))(seq 0 8));[|reflexivity].
 unfold declarationRow,declWord;apply map_ext;intro field;rewrite row_address;reflexivity.
Qed.
Lemma name_frame names before after handle value:
 AguaLErecGraphFrame.Frame before after->NameStores names before->
 FrontNameMeaning before handle value->FrontNameMeaning after handle value.
Proof.
 intros Frame Names[fuel Read];exists fuel.
 rewrite(AguaLErecGraphFrame.name_decoder names before after fuel handle Frame Names);exact Read.
Qed.
Lemma expression_frame names levels lists graph before after handle value:
 AguaLErecGraphFrame.Frame before after->NameStores names before->
 UniverseListsObserved lists before->ExprObserved graph before->
 FullExpressionReadback levels before handle value->FullExpressionReadback levels after handle value.
Proof.
 intros Frame Names Lists Expressions[nf[lf[ef Read]]].
 pose proof(AguaLErecGraphFrame.name_stores names before after Frame Names)as NamesAfter.
 pose proof(AguaLErecGraphFrame.universe_graph lists before after Frame Lists)as ListsAfter.
 pose proof(AguaLErecGraphFrame.expression_graph graph before after Frame Expressions)as ExpressionsAfter.
 pose proof(full_memory_expr_readback levels graph before nf lf ef handle value Expressions Read)as Meaning.
 pose proof(full_memory_expr_meaning_extend names levels lists lists graph graph before after
  nf lf nf lf Names NamesAfter Lists ListsAfter (fun _ _ At=>At)(fun _ _ At=>At)
  (Nat.le_refl nf)(Nat.le_refl lf)handle value Meaning)as MeaningAfter.
 exists nf,lf,(exprDepth Syntax.Name Syntax.Level(syntaxToExpr value)).
 unfold denoteFullMemoryExpr;rewrite(expr_memory_readback _ _ _ _ _ graph _ ExpressionsAfter).
 apply syntax_expr_complete;[exact MeaningAfter|apply Nat.le_refl].
Qed.
Theorem invocation names levels lists graph p fuel name allocName copyName index kind s values final cv:
 AguaLErecAllocMeaning.PoolSmall(heap s)->NameStores names(heap s)->UniverseListsObserved lists(heap s)->ExprObserved graph(heap s)->
 ConstantWordsMeaning levels(heap s)(declarationRow(heap s)index)cv->
 lookup p name=Some(ciFunction allocName copyName)->
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 invoke p(exec p fuel)name[index;kind]s=Ok(values,final)->
 exists pointer,values=[pointer]/\ConstantRecordMeaning levels(heap final)pointer cv/\
 nth 0(recordWords(heap final)pointer 8)(W 0)=kind/\
 U(readWord(heap final)(tier0 1)(W 129))=U pointer+8.
Proof.
 intros Small Names Lists Expressions Constant Lookup AllocLookup CopyLookup Run.
 rewrite row_words in Constant;destruct Constant as[Name[Params Ty]];cbn[nth]in Name,Params,Ty.
 pose proof(AguaLErecGraphFrame.invocation p fuel name allocName copyName index kind s values final
  Small Lookup AllocLookup CopyLookup Run)as Frame.
 destruct(AguaLErecCiReadback.pool p fuel name allocName copyName index kind s values final
  Small Lookup AllocLookup CopyLookup Run)
 as(lo & amount & base & pointer & Lo & Amount & Base & Values & Pointer & NoWrap & Fields & Top & Earlier).
 destruct(AguaLErecParameterWords.invocation p fuel name allocName copyName index kind s values final
  Small Lookup AllocLookup CopyLookup Run)
 as(lo' & amount' & base' & pointer' & Lo' & Amount' & Base' & Values' & Pointer' & Parameters).
 assert(LoSame:lo'=lo)by congruence;assert(AmountSame:amount'=amount)by congruence.
 assert(BaseSame:base'=base)by congruence;assert(PointerSame:pointer'=pointer)by congruence.
 subst lo' amount' base' pointer'.
 change(amount=declWord(heap s)index 4)in Amount.
 change(lo=declWord(heap s)index 3)in Lo.
 assert(ParameterSlice:recordWords(heap final)base(Z.to_nat(U amount))=
  map mask32(paramWords(heap s)lo amount)).
 { rewrite Base,Lo,Amount;exact Parameters. }
 assert(Unmasked:map mask32(paramWords(heap s)lo amount)=paramWords(heap s)lo amount).
 { rewrite <-(AguaLErecParameterWords.source_parameters(heap s)lo amount).
   apply(AguaLErecParameterWords.named_parameters names(heap s)lo amount(cv_lparams cv));
   [exact Names|rewrite Lo,Amount;exact Params]. }
 exists pointer;split;[exact Values|split].
 - unfold ConstantRecordMeaning;rewrite Fields;cbn[constantFields nth].
   split.
   + unfold mask32;rewrite(AguaLInstallNameMask.identity names(heap s)_ _ Names Name).
     exact(name_frame names(heap s)(heap final)_ _ Frame Names Name).
   + split.
     * rewrite ParameterSlice,Unmasked,Lo,Amount.
       induction Params;constructor;[exact(name_frame names(heap s)(heap final)_ _ Frame Names H)|exact IHParams].
     * unfold mask32;rewrite(AguaLInstallExprMask.identity levels(heap s)_ _ Ty).
       exact(expression_frame names levels lists graph(heap s)(heap final)_ _ Frame Names Lists Expressions Ty).
 - split;[rewrite Fields;reflexivity|exact Top].
Qed.
End AguaLErecCiDenotation.
Print Assumptions AguaLErecCiDenotation.invocation.
