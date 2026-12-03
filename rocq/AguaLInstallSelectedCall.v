(** Source-only draft. The executed dispatch selects a concrete callee from
    the physical tag and the original pin scan. Its guard Result is retained;
    this does not prove the selected callee's installation semantics. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax.
From ConLeche Require Import BlockInstall.
From ConLeche Require Import SourceCheckerSplit.
From ConLeche Require Import SourceValueInstall.
From ConLeche Require Import CachedIndexedValues.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLArenaNameGraph.
From ConLeche Require Import AguaLArenaNameStores.
From ConLeche Require Import AguaLFrontDeclRowMeaning.
From ConLeche Require Import AguaLRomNamesPins.
From ConLeche Require Import AguaLInstallRowName.
From ConLeche Require Import AguaLInstallStepGoCode.
From ConLeche Require Import AguaLInstallActions.
From ConLeche Require Import AguaLInstallResultShape.
From ConLeche Require Import AguaLInstallSourceSelection.
From ConLeche Require Import AguaCheckerReservedNameValues.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontDeclRowMeaning
 AguaLRomNamesPins AguaLInstallRowName AguaLInstallStepGoCode
 AguaLInstallActions AguaLInstallResultShape AguaLInstallSourceSelection.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallSelectedCall.
Local Opaque AguaCheckerSourceProgram exec invoke U W X64Words.eqb
 immediate deferred pinned SourceValueInstall.guards SourceValueInstall.group.

Lemma sequence_early_return p fuel first rest s:
 (forall result after,step p(exec p fuel)first s=Ok(result,after)->ReturnedShape result)->
 step p(exec p fuel)(Seq first rest)s=step p(exec p fuel)first s.
Proof.
 intro Shape;cbn[step].
 destruct(step p(exec p fuel)first s)as[[result after]|error]eqn:Run;cbn[bind];[|reflexivity].
 destruct(Shape result after eq_refl)as[accumulator[pending[Return|Return]]];
 subst result;reflexivity.
Qed.
Lemma guarded_true p fuel condition first rest s:
 evalC condition s=Ok true->
 (forall result after,step p(exec p fuel)first s=Ok(result,after)->ReturnedShape result)->
 step p(exec p fuel)(Seq(Ite condition first Skip)rest)s=step p(exec p fuel)first s.
Proof.
 intros Condition Shape;cbn[step];rewrite Condition;cbn[bind].
 change(step p(exec p fuel)(Seq first rest)s=step p(exec p fuel)first s).
 apply sequence_early_return;exact Shape.
Qed.
Lemma guarded_false p fuel condition first rest s:
 evalC condition s=Ok false->
 step p(exec p fuel)(Seq(Ite condition first Skip)rest)s=step p(exec p fuel)rest s.
Proof. intro Condition;cbn[step];rewrite Condition;reflexivity. Qed.

Lemma definition_dispatch p fuel pinName checkName valueName s:
 locals s 2%nat=W 2->
 step p(exec p fuel)(dispatch pinName checkName valueName)s=
 step p(exec p fuel)(pinned pinName checkName valueName(W 15)(W 30)(W 1)(W 0))s.
Proof.
 intro Tag;unfold dispatch;apply guarded_true.
 - cbn[evalC evalE evalCmp bind];rewrite Tag,X64Words.eqb_refl;reflexivity.
 - intros;eapply pinned_shape;eassumption.
Qed.
Lemma three_not_two:X64Words.eqb(W 3)(W 2)=false.
Proof. vm_compute;reflexivity. Qed.
Lemma four_not_two:X64Words.eqb(W 4)(W 2)=false.
Proof. vm_compute;reflexivity. Qed.
Lemma four_not_three:X64Words.eqb(W 4)(W 3)=false.
Proof. vm_compute;reflexivity. Qed.
Lemma theorem_dispatch p fuel pinName checkName valueName s:
 locals s 2%nat=W 3->
 step p(exec p fuel)(dispatch pinName checkName valueName)s=
 step p(exec p fuel)(deferred valueName(W 2)(W 1))s.
Proof.
 intro Tag;unfold dispatch;erewrite guarded_false.
 - apply guarded_true.
   + cbn[evalC evalE evalCmp bind];rewrite Tag,X64Words.eqb_refl;reflexivity.
   + intros;eapply deferred_shape;eassumption.
 - cbn[evalC evalE evalCmp bind];rewrite Tag,three_not_two;reflexivity.
Qed.
Lemma opaque_dispatch p fuel pinName checkName valueName s:
 locals s 2%nat=W 4->
 step p(exec p fuel)(dispatch pinName checkName valueName)s=
 step p(exec p fuel)(pinned pinName checkName valueName(W 44)(W 46)(W 0)(W 2))s.
Proof.
 intro Tag;unfold dispatch;erewrite guarded_false.
 - erewrite guarded_false.
   + apply guarded_true.
     * cbn[evalC evalE evalCmp bind];rewrite Tag,X64Words.eqb_refl;reflexivity.
     * intros;eapply pinned_shape;eassumption.
   + cbn[evalC evalE evalCmp bind];rewrite Tag,four_not_three;reflexivity.
 - cbn[evalC evalE evalCmp bind];rewrite Tag,four_not_two;reflexivity.
Qed.

Local Transparent pinned.
Theorem pinned_execution p fuel pinName checkName valueName first last flag kind s signal final:
 step p(exec p fuel)(pinned pinName checkName valueName first last flag kind)s=Ok(signal,final)->
 exists values called,
 invoke p(exec p fuel)pinName[locals s 3%nat;first;last]s=Ok(values,called)/\
 (if X64Words.eqb(hd(W 0)values)(W 0)
  then step p(exec p fuel)(deferred valueName flag kind)(setLocs called[4%nat]values)=Ok(signal,final)
  else step p(exec p fuel)(immediate checkName)(setLocs called[4%nat]values)=Ok(signal,final)).
Proof.
 intro Run;unfold pinned in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)pinName[locals s 3%nat;first;last]s)
  as[[values called]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 exists values,called;split;[reflexivity|].
 cbn[step evalC evalCmp evalE setLocs setLoc locals hd tl Nat.eqb bind]in Run.
 destruct(X64Words.eqb(hd(W 0)values)(W 0));cbn[negb bind step]in Run.
 - exact Run.
 - change(step p(exec p fuel)(Seq(immediate checkName)(deferred valueName flag kind))
     (setLocs called[4%nat]values)=Ok(signal,final))in Run.
   rewrite sequence_early_return in Run;[exact Run|intros;eapply immediate_shape;eassumption].
Qed.
Local Opaque pinned.

(** This relation exposes the actual invocation and return instruction. It
    imposes no source-level correctness contract on either callee. *)
Definition SelectedCall p fuel checkName valueName flag kind (defer:bool) s signal final:=
 if defer then exists values called,
  invoke p(exec p fuel)valueName[locals s 0%nat;locals s 1%nat;flag;kind]s=Ok(values,called)/\
  signal=Returned[hd(W 0)values;W 1;hd(W 0)(tl values)]/\final=setLocs called[5%nat;7%nat]values
 else exists values called,
  invoke p(exec p fuel)checkName[locals s 0%nat;locals s 1%nat]s=Ok(values,called)/\
  signal=Returned[hd(W 0)values;W 0;W 0]/\final=setLocs called[5%nat]values.
Lemma selected_call p fuel checkName valueName flag kind (defer:bool) s signal final:
 (if defer then step p(exec p fuel)(deferred valueName flag kind)s=Ok(signal,final)
  else step p(exec p fuel)(immediate checkName)s=Ok(signal,final))->
 SelectedCall p fuel checkName valueName flag kind defer s signal final.
Proof.
 destruct defer;intro Run;unfold SelectedCall.
 - exact(deferred_run p fuel valueName flag kind s signal final Run).
 - exact(immediate_run p fuel checkName s signal final Run).
Qed.

Theorem definition_executed before graph levels index cv value hint fe fuel s signal final:
 NameStores graph before->nameScratchOpen graph=false->
 words(heap s)(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index(DeclDefn cv value hint)->
 NamesPinned before(W 1)checkerReservedPrimaryNames->
 (forall position,readWord(heap s)(tier0 128)position=readWord before(tier0 128)position)->
 locals s 2%nat=readWord(heap s)(tier0 67)(installTagIndex index)->
 locals s 3%nat=installName(heap s)index->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (dispatch "pin_in" "check_decl" "install_value")s=Ok(signal,final)->
 exists pinValues,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pin_in"
  [installName(heap s)index;W 15;W 30]s=Ok(pinValues,s)/\
 SourceValueInstall.valueStep fe(DeclDefn cv value hint)=
  (if X64Words.eqb(hd(W 0)pinValues)(W 0)then
   Some(BlockInstallation.bind(SourceValueInstall.guards fe cv value)(fun _=>
    BlockInstallation.ret(CIDefn cv value hint,
     SourceValueInstall.group SourceCheckerSplit.DefinitionValue cv value)))else None)/\
 SelectedCall AguaCheckerSourceProgram fuel "check_decl" "install_value"(W 1)(W 0)
  (X64Words.eqb(hd(W 0)pinValues)(W 0))(setLocs s[4%nat]pinValues)signal final.
Proof.
 intros Stores Closed Rows Declaration Pins Reads TagLocal NameLocal Run.
 pose proof(physical_tag levels before(heap s)index(DeclDefn cv value hint)Rows Declaration)as Tag.
 change(readWord(heap s)(tier0 67)(installTagIndex index)=W 2)in Tag.
 rewrite Tag in TagLocal.
 rewrite(definition_dispatch AguaCheckerSourceProgram fuel "pin_in" "check_decl" "install_value"s TagLocal)in Run.
 destruct(pinned_execution AguaCheckerSourceProgram fuel "pin_in" "check_decl" "install_value"
  (W 15)(W 30)(W 1)(W 0)s signal final Run)as[pinValues[called[PinRun Action]]].
 rewrite NameLocal in PinRun.
 destruct(definition_selection before graph levels index cv value hint fe fuel s pinValues called
  Stores Closed Rows Declaration Pins Reads PinRun)as[Same Source].
 subst called;exists pinValues;split;[exact PinRun|split;[exact Source|]].
 eapply selected_call;exact Action.
Qed.
Theorem theorem_executed levels before index cv value fe fuel s signal final:
 words(heap s)(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index(DeclThm cv value)->
 locals s 2%nat=readWord(heap s)(tier0 67)(installTagIndex index)->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (dispatch "pin_in" "check_decl" "install_value")s=Ok(signal,final)->
 SourceValueInstall.valueStep fe(DeclThm cv value)=
  Some(BlockInstallation.bind(CachedIndexedValues.header fe cv)(fun _=>
   BlockInstallation.ret(CIThm cv,SourceValueInstall.group SourceCheckerSplit.TheoremValue cv value)))/\
 SelectedCall AguaCheckerSourceProgram fuel "check_decl" "install_value"(W 2)(W 1)true s signal final.
Proof.
 intros Rows Declaration TagLocal Run.
 destruct(theorem_selection levels before(heap s)index cv value fe Rows Declaration)as[Tag Source].
 rewrite Tag in TagLocal;split;[exact Source|].
 rewrite(theorem_dispatch AguaCheckerSourceProgram fuel "pin_in" "check_decl" "install_value"s TagLocal)in Run.
 exact(selected_call AguaCheckerSourceProgram fuel "check_decl" "install_value"(W 2)(W 1)true s signal final Run).
Qed.
Theorem opaque_executed before graph levels index cv value fe fuel s signal final:
 NameStores graph before->nameScratchOpen graph=false->
 words(heap s)(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index(DeclOpaque cv value)->
 NamesPinned before(W 1)checkerReservedPrimaryNames->
 (forall position,readWord(heap s)(tier0 128)position=readWord before(tier0 128)position)->
 locals s 2%nat=readWord(heap s)(tier0 67)(installTagIndex index)->
 locals s 3%nat=installName(heap s)index->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (dispatch "pin_in" "check_decl" "install_value")s=Ok(signal,final)->
 exists pinValues,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pin_in"
  [installName(heap s)index;W 44;W 46]s=Ok(pinValues,s)/\
 SourceValueInstall.valueStep fe(DeclOpaque cv value)=
  (if X64Words.eqb(hd(W 0)pinValues)(W 0)then
   Some(BlockInstallation.bind(SourceValueInstall.guards fe cv value)(fun _=>
    BlockInstallation.ret(CIAxiom cv,
     SourceValueInstall.group SourceCheckerSplit.OpaqueValue cv value)))else None)/\
 SelectedCall AguaCheckerSourceProgram fuel "check_decl" "install_value"(W 0)(W 2)
  (X64Words.eqb(hd(W 0)pinValues)(W 0))(setLocs s[4%nat]pinValues)signal final.
Proof.
 intros Stores Closed Rows Declaration Pins Reads TagLocal NameLocal Run.
 pose proof(physical_tag levels before(heap s)index(DeclOpaque cv value)Rows Declaration)as Tag.
 change(readWord(heap s)(tier0 67)(installTagIndex index)=W 4)in Tag.
 rewrite Tag in TagLocal.
 rewrite(opaque_dispatch AguaCheckerSourceProgram fuel "pin_in" "check_decl" "install_value"s TagLocal)in Run.
 destruct(pinned_execution AguaCheckerSourceProgram fuel "pin_in" "check_decl" "install_value"
  (W 44)(W 46)(W 0)(W 2)s signal final Run)as[pinValues[called[PinRun Action]]].
 rewrite NameLocal in PinRun.
 destruct(opaque_selection before graph levels index cv value fe fuel s pinValues called
  Stores Closed Rows Declaration Pins Reads PinRun)as[Same Source].
 subst called;exists pinValues;split;[exact PinRun|split;[exact Source|]].
 eapply selected_call;exact Action.
Qed.
End AguaLInstallSelectedCall.
Print Assumptions AguaLInstallSelectedCall.definition_executed.
Print Assumptions AguaLInstallSelectedCall.theorem_executed.
Print Assumptions AguaLInstallSelectedCall.opaque_executed.
