(** Copying and publishing declaration rows retains every frontend name,
    expression, byte-backed literal, and parameter allocation interpretation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLBceState AguaLArenaWriteRecord
 AguaLPrepCopy AguaLPrepBack AguaLPrepCopyFrame AguaLPrepBackFrame AguaLPrepCopyBackSource
 AguaLFrontTenSourceState AguaLFrontLowArrayFrame AguaLFrontLowArrayState AguaLFrontDeclMemoryFrame AguaLFrontDeclSourceState
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontDeclMeaningFrame AguaLFrontInductiveReadbackFrame.
Import X64Words AguaL AguaLArenaMemory AguaLBceState AguaLArenaWriteRecord AguaLPrepCopy AguaLPrepBack AguaLPrepCopyBackSource
 AguaLFrontTenSourceState AguaLFrontLowArrayFrame AguaLFrontLowArrayState AguaLFrontDeclMemoryFrame AguaLFrontDeclSourceState
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontDeclMeaningFrame AguaLFrontInductiveReadbackFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPreparePublicationState.
Definition publication m out buffer count:=set64(publishedMemory m out buffer count)(tier0 67)(W 0)count.
Theorem copy_low m out buffer count:LowArrayFrame m(copiedMemory m out buffer count).
Proof.
 intros a Low;unfold copiedMemory;apply AguaLPrepCopyFrame.arrays.
 intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;lia.
Qed.
Theorem back_decl m out buffer count:DeclWriteFrame(copiedMemory m out buffer count)(publication m out buffer count).
Proof.
 unfold publication,publishedMemory;constructor.
 - intros a Other;rewrite words_set64_other;[apply AguaLPrepBackFrame.arrays|];
   intro Same;subst a;apply Other;unfold DeclStorageArray;left;reflexivity.
 - intro a;rewrite size_set64;apply AguaLPrepBackFrame.sizes.
Qed.
Theorem parameters m out buffer count:words(publication m out buffer count)(tier0 68)=words m(tier0 68).
Proof.
 unfold publication,publishedMemory,copiedMemory;rewrite words_set64_other by discriminate.
 rewrite AguaLPrepBackFrame.arrays by discriminate;apply AguaLPrepCopyFrame.arrays;discriminate.
Qed.
Theorem source names levels lists graph persistent scratch m out buffer count handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch(publication m out buffer count)handles nameHandles levelHandles raw.
Proof.
 intro Before;apply(decl_source_state names levels lists graph persistent scratch(copiedMemory m out buffer count)
 (publication m out buffer count)handles nameHandles levelHandles raw raw);try reflexivity.
 - exact(low_array_source names levels lists graph persistent scratch m(copiedMemory m out buffer count)handles nameHandles levelHandles raw Before(copy_low m out buffer count)).
 - apply back_decl.
Qed.
Theorem ready m out buffer count:ParamReady m->ParamReady(publication m out buffer count).
Proof. unfold ParamReady,ParamSmall,readWord;rewrite parameters;intro Ready;exact Ready. Qed.
Theorem prefix m out buffer count:ParamPrefix m(publication m out buffer count)(readWord m(tier0 68)(W 0)).
Proof. intros index Inside;unfold readWord;rewrite parameters;reflexivity. Qed.
Theorem header m out buffer count:readWord(publication m out buffer count)(tier0 68)(W 0)=readWord m(tier0 68)(W 0).
Proof. unfold readWord;rewrite parameters;reflexivity. Qed.
Theorem readback names levels lists graph persistent scratch m out buffer count handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 InductiveReadbackFrame levels levels m(publication m out buffer count).
Proof.
 intro Before;pose proof(source names levels lists graph persistent scratch m out buffer count handles nameHandles levelHandles raw Before)as After.
 constructor.
 - exact(declaration_name_frame names levels lists graph persistent scratch m(publication m out buffer count)handles nameHandles levelHandles raw Before After).
 - exact(declaration_expression_frame names levels lists graph persistent scratch m(publication m out buffer count)handles nameHandles levelHandles raw Before After).
Qed.
End AguaLPreparePublicationState.
Print Assumptions AguaLPreparePublicationState.readback.
