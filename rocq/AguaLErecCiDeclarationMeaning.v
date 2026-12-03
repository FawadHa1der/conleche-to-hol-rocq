(** The ordinary cases of the upstream EnvRec.decCI and DeclRec.stepCI
    layouts. Decode the actual CI output's kind, value and hint in addition
    to its constant value. The input declaration is already represented;
    no semantic decoder or frame for the output is supplied. This does not
    cover inductive/constructor/recursor records or the later installer
    calls, which can allocate into the expression graphs. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL.
From ConLeche Require Import AguaLArenaMemory AguaLArenaNameStores
 AguaLArenaUniverseListPhysical AguaLArenaExprObservation.
From ConLeche Require Import AguaLFrontDeclAcceptedMetadata AguaLFrontDeclRichAssembly
 AguaLFrontDeclRowMeaning AguaLFrontApplyDeclCode.
From ConLeche Require Import AguaLDlpCopy AguaLErecAlloc AguaLErecAllocMeaning
 AguaLErecCiCode AguaLErecCiWrites AguaLErecCiReadback AguaLErecStoredFields
 AguaLErecGraphFrame AguaLInstallExprMask AguaLErecCiDenotation.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLFrontDeclAcceptedMetadata
 AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLFrontApplyDeclCode
 AguaLDlpCopy AguaLErecAlloc AguaLErecAllocMeaning AguaLErecCiCode AguaLErecCiWrites
 AguaLErecCiReadback AguaLErecStoredFields AguaLErecCiDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecCiDeclarationMeaning.

Definition RecordHint code height hint:=match hint with
 |HintOpaque=>code=W 0
 |HintAbbrev=>code=W 1
 |HintRegular n=>code=W 2 /\ Z.to_nat(U height)=n
 end.

Definition OrdinaryRecordMeaning levels m pointer ci:=
 let fields:=recordWords m pointer 8 in
 match ci with
 |CIAxiom cv=>nth 0 fields(W 0)=W 0 /\ ConstantRecordMeaning levels m pointer cv
 |CIDefn cv value hint=>nth 0 fields(W 0)=W 1 /\
   ConstantRecordMeaning levels m pointer cv /\
   FullExpressionReadback levels m(nth 5 fields(W 0))value /\
   RecordHint(nth 6 fields(W 0))(nth 7 fields(W 0))hint
 |CIThm cv=>nth 0 fields(W 0)=W 2 /\ ConstantRecordMeaning levels m pointer cv
 |_=>False
 end.

Definition stepCI kind declaration:=match declaration with
 |DeclDefn cv value hint=>if X64Words.eqb kind(W 1)then Some(CIDefn cv value hint)else None
 |DeclThm cv _=>if X64Words.eqb kind(W 2)then Some(CIThm cv)else None
 |DeclOpaque cv _=>if X64Words.eqb kind(W 0)then Some(CIAxiom cv)else None
 |_=>None
 end.

Local Opaque U W add readWord invoke exec.

Lemma hint_translation code height hint:
 HintWords code height hint->RecordHint(hintCode code)height hint.
Proof.
 destruct hint;cbn[HintWords RecordHint];intro Hint.
 - rewrite Hint;vm_compute;reflexivity.
 - rewrite Hint;vm_compute;reflexivity.
 - destruct Hint as[Code Height];rewrite Code;split;[vm_compute;reflexivity|exact Height].
Qed.

Theorem value_fields names levels lists graph p fuel name allocName copyName index kind s values final cv value:
 PoolSmall(heap s)->NameStores names(heap s)->UniverseListsObserved lists(heap s)->ExprObserved graph(heap s)->
 ConstantWordsMeaning levels(heap s)(declarationRow(heap s)index)cv->
 FullExpressionReadback levels(heap s)(declWord(heap s)index 6)value->
 lookup p name=Some(ciFunction allocName copyName)->
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 invoke p(exec p fuel)name[index;kind]s=Ok(values,final)->
 exists pointer,values=[pointer] /\ ConstantRecordMeaning levels(heap final)pointer cv /\
 FullExpressionReadback levels(heap final)(nth 5(recordWords(heap final)pointer 8)(W 0))value /\
 nth 0(recordWords(heap final)pointer 8)(W 0)=kind /\
 nth 6(recordWords(heap final)pointer 8)(W 0)=hintCode(declWord(heap s)index 7) /\
 nth 7(recordWords(heap final)pointer 8)(W 0)=declWord(heap s)index 8.
Proof.
 intros Small Names Lists Expressions Constant Body Lookup AllocLookup CopyLookup Run.
 destruct(AguaLErecCiDenotation.invocation names levels lists graph p fuel name allocName copyName
  index kind s values final cv Small Names Lists Expressions Constant Lookup AllocLookup CopyLookup Run)
 as(pointer & Values & Meaning & Kind & Top).
 destruct(AguaLErecCiReadback.pool p fuel name allocName copyName index kind s values final
  Small Lookup AllocLookup CopyLookup Run)
 as(lo & amount & base & returned & Lo & Amount & Base & Returned & Address & NoWrap & Fields & Rest).
 assert(Same:returned=pointer)by congruence;subst returned.
 pose proof(AguaLErecGraphFrame.invocation p fuel name allocName copyName index kind s values final
  Small Lookup AllocLookup CopyLookup Run)as Frame.
 exists pointer;split;[exact Values|split;[exact Meaning|split]].
 - rewrite Fields;cbn[constantFields nth];unfold mask32.
   rewrite(AguaLInstallExprMask.identity levels(heap s)_ _ Body).
   exact(expression_frame names levels lists graph(heap s)(heap final)_ _ Frame Names Lists Expressions Body).
 - split;[exact Kind|rewrite Fields;split;reflexivity].
Qed.

Theorem selected names levels lists graph p fuel name allocName copyName index kind s values final declaration ci:
 PoolSmall(heap s)->NameStores names(heap s)->UniverseListsObserved lists(heap s)->ExprObserved graph(heap s)->
 DeclarationRowMeaning levels(heap s)index declaration->stepCI kind declaration=Some ci->
 lookup p name=Some(ciFunction allocName copyName)->
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 invoke p(exec p fuel)name[index;kind]s=Ok(values,final)->
 exists pointer,values=[pointer] /\ OrdinaryRecordMeaning levels(heap final)pointer ci.
Proof.
 intros Small Names Lists Expressions Declaration Selected Lookup AllocLookup CopyLookup Run.
 destruct declaration as[cv|cv value hint|cv value|cv value|basis|block parameters|quot cv];
  cbn[stepCI]in Selected;try discriminate.
 all:match type of Selected with context[X64Words.eqb ?actual ?expected]=>
   destruct(X64Words.eqb actual expected)eqn:Kind;[apply eqb_spec in Kind;subst actual|discriminate]
 end.
 all:injection Selected as Selected;subst ci.
 all:destruct Declaration as(cv0 & value0 & Constant & Form & Body).
 all:inversion Form;subst.
 - assert(HasValue:declHasValue(nth 0(declarationRow(heap s)index)(W 0))=true).
   { change(declHasValue(readWord(heap s)(tier0 67)
       (AguaLFrontDeclPushGeometry.AguaLFrontDeclPushGeometry.declField index 0))=true).
     rewrite <-H;reflexivity. }
   pose proof(Body HasValue)as Value;rewrite row_words in Value;cbn[nth]in Value.
   destruct(value_fields names levels lists graph p fuel name allocName copyName index(W 1)
    s values final cv value Small Names Lists Expressions Constant Value Lookup AllocLookup CopyLookup Run)
   as(pointer & Values & Meaning & ValueMeaning & Kind & Code & Height).
   exists pointer;split;[exact Values|].
   cbn[OrdinaryRecordMeaning];split;[exact Kind|split;[exact Meaning|split;[exact ValueMeaning|]]].
   rewrite Code,Height;apply hint_translation.
   match goal with Hhint:HintWords _ _ hint|-_=>
     change(HintWords(nth 6(declarationRow(heap s)index)(W 0))
       (nth 7(declarationRow(heap s)index)(W 0))hint)in Hhint;
     rewrite row_words in Hhint;cbn[nth]in Hhint;exact Hhint
   end.
 - destruct(AguaLErecCiDenotation.invocation names levels lists graph p fuel name allocName copyName
    index(W 2)s values final cv Small Names Lists Expressions Constant Lookup AllocLookup CopyLookup Run)
   as(pointer & Values & Meaning & Kind & Top).
   exists pointer;split;[exact Values|split;assumption].
 - destruct(AguaLErecCiDenotation.invocation names levels lists graph p fuel name allocName copyName
    index(W 0)s values final cv Small Names Lists Expressions Constant Lookup AllocLookup CopyLookup Run)
   as(pointer & Values & Meaning & Kind & Top).
   exists pointer;split;[exact Values|split;assumption].
Qed.
End AguaLErecCiDeclarationMeaning.
Print Assumptions AguaLErecCiDeclarationMeaning.selected.
