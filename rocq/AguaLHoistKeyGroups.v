(** Finite ordered groups compose physical expression meanings and
    visited-handle runs without resetting the shared visited state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLHoistHandleModel SourceUsedConstantsReferences
 SourceUsedConstantsSequence SourceUsedConstantsDeclarations.
Import ListNotations X64Words AguaLHoistHandleModel SourceUsedConstantsReferences
 SourceUsedConstantsSequence SourceUsedConstantsDeclarations.
Unset Implicit Arguments.
Module AguaLHoistKeyGroups.
Theorem relation_mono(A B:Type)(R S:A->B->Prop):
 (forall a b,R a b->S a b)->forall left right,Forall2 R left right->Forall2 S left right.
Proof. intros Imply left right Relation;induction Relation;constructor;auto. Qed.
Theorem relation_append(A B:Type)(R:A->B->Prop)left right more rest:
 Forall2 R left right->Forall2 R more rest->Forall2 R(left++more)(right++rest).
Proof. intros Prefix Suffix;induction Prefix;cbn[app];[exact Suffix|constructor;assumption]. Qed.
Theorem flatten(A B:Type)(R:A->B->Prop)left right:
 Forall2(Forall2 R)left right->Forall2 R(concat left)(concat right).
Proof. intro Groups;induction Groups;[constructor|cbn[concat];apply relation_append;assumption]. Qed.
Theorem runs_append names graph seen accumulated first middleSeen middleNames rest finalSeen finalNames:
 Runs names graph seen accumulated first middleSeen middleNames->
 Runs names graph middleSeen middleNames rest finalSeen finalNames->
 Runs names graph seen accumulated(first++rest)finalSeen finalNames.
Proof.
 intro Prefix;revert rest finalSeen finalNames;induction Prefix;intros suffix lastSeen lastNames Suffix;cbn[app].
 - exact Suffix.
 - eapply AguaLHoistHandleModel.next;[eassumption|apply IHPrefix;exact Suffix].
Qed.
Theorem references_append left right:referencesMany(left++right)=referencesMany left++referencesMany right.
Proof. unfold referencesMany;rewrite map_app,concat_app;reflexivity. Qed.
Theorem references_groups groups infos:
 Forall2(fun expressions info=>referencesMany expressions=referencesMany(infoExpressions info))groups infos->
 referencesMany(concat groups)=referencesMany(concat(map infoExpressions infos)).
Proof.
 intro Groups;induction Groups;[reflexivity|cbn[concat map];rewrite !references_append,H,IHGroups;reflexivity].
Qed.
End AguaLHoistKeyGroups.
Print Assumptions AguaLHoistKeyGroups.runs_append.
