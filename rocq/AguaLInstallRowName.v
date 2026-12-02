(** The installer's literal masked name load retains the ordinary source
    declaration name across scratch-entry changes to unrelated arrays. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLDeclRowNames AguaLInstallNameMask.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLDeclRowNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallRowName.
Definition installTagIndex index:=add(W 1)(mul(W 8)index).
Definition installNameIndex index:=add(W 2)(mul(W 8)index).
Definition installName m index:=evalBin BAnd(readWord m(tier0 67)(installNameIndex index))(W 4294967295).
Lemma tag_index index:installTagIndex index=declField index 0.
Proof. unfold installTagIndex,declField;rewrite add_zero;apply decl_lookup_base. Qed.
Lemma name_index index:installNameIndex index=declField index 1.
Proof.
 unfold installNameIndex,declField;rewrite <-decl_lookup_base.
 rewrite(X64CompilerBin.add_comm(add(W 1)(mul(W 8)index))(W 1)),<-add_assoc.
 reflexivity.
Qed.
Theorem ordinary graph levels before after index declaration:
 NameStores graph before->words after(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index declaration->
 exists cv value,
 decl_names declaration=[cv_name cv]/\
 FrontNameMeaning before(installName after index)(cv_name cv)/\
 DeclarationForm cv value(nth 7(declarationRow before index)(W 0))
  [readWord after(tier0 67)(installTagIndex index);nth 6(declarationRow before index)(W 0)]declaration.
Proof.
 intros Stores Array(cv & value & [Name [Params TypeRead]] & Form & Body).
 pose proof(declaration_form_names cv value(nth 7(declarationRow before index)(W 0))
  (nth 0(declarationRow before index)(W 0))(nth 6(declarationRow before index)(W 0))declaration Form)as[Names Tag].
 exists cv,value;split;[exact Names|split].
 - cbn[declarationRow seq map nth]in Name.
   unfold installName;rewrite name_index.
   assert(Read:readWord after(tier0 67)(declField index 1)=readWord before(tier0 67)(declField index 1)).
   { unfold readWord;rewrite Array;reflexivity. }
   rewrite Read;exact(eq_ind_r (fun handle=>FrontNameMeaning before handle(cv_name cv)) Name
    (AguaLInstallNameMask.identity graph before _ _ Stores Name)).
 - rewrite tag_index.
   assert(Read:readWord after(tier0 67)(declField index 0)=readWord before(tier0 67)(declField index 0)).
   { unfold readWord;rewrite Array;reflexivity. }
   rewrite Read;exact Form.
Qed.
End AguaLInstallRowName.
Print Assumptions AguaLInstallRowName.ordinary.
