(** Completed physical handles cover all references of their unique
    expression meaning; only explicitly active ancestors are exempt. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLArenaExprMeaningExtension
 SourceUsedConstantsReferences AguaLHoistMeaningUnique.
Import ListNotations X64Words AguaLArenaExprGraph AguaLArenaExprMeaningExtension SourceUsedConstantsReferences.
Unset Implicit Arguments.
Module AguaLHoistHandleCoverageState.
Section Meaning.
Variable names:word->option Name.
Variable levels:word->option Level.
Variable lists:word->option(list Level).
Variable graph:exprGraph.
Definition HandleFinished active seen accumulated:=forall key expression,
 In key seen->FrontExprMeaning names levels lists graph key expression->~In key active->Covered expression accumulated.
Definition HandleAbove expression active:=forall key old,
 In key active->FrontExprMeaning names levels lists graph key old->treeSize expression<treeSize old.
Theorem finished_mono active seen before after:
 incl before after->HandleFinished active seen before->HandleFinished active seen after.
Proof. intros Inclusion Ready key expression Seen Meaning Outside;apply(covered_mono expression before after Inclusion);apply Ready with(key:=key);assumption. Qed.
Theorem mark parent active seen accumulated:
 HandleFinished active seen accumulated->HandleFinished(parent::active)(parent::seen)accumulated.
Proof.
 intros Ready key expression Seen Meaning Outside;destruct Seen as[Same|Seen];[subst key;exfalso;apply Outside;left;reflexivity|].
 apply Ready with(key:=key);[exact Seen|exact Meaning|intro Active;apply Outside;right;exact Active].
Qed.
Theorem finish_parent parent expression active seen accumulated:
 FrontExprMeaning names levels lists graph parent expression->
 HandleFinished(parent::active)seen accumulated->Covered expression accumulated->HandleFinished active seen accumulated.
Proof.
 intros Parent Ready Cover key value Seen Meaning Outside;destruct(X64Words.eqb parent key)eqn:Same.
 - apply X64Words.eqb_spec in Same;subst key.
   pose proof(AguaLHoistMeaningUnique.source _ _ _ _ _ _ _ Parent Meaning)as Unique;subst value;exact Cover.
 - apply X64Words.eqb_false in Same;apply Ready with(key:=key);[exact Seen|exact Meaning|].
   intros[Equal|Active];[apply Same;exact Equal|apply Outside;exact Active].
Qed.
Theorem above_child parent expression child active:
 FrontExprMeaning names levels lists graph parent expression->treeSize child<treeSize expression->
 HandleAbove expression active->HandleAbove child(parent::active).
Proof.
 intros Parent Smaller Above key old[Same|Active]Meaning.
 - subst key;pose proof(AguaLHoistMeaningUnique.source _ _ _ _ _ _ _ Parent Meaning)as Unique;subst old;exact Smaller.
 - specialize(Above key old Active Meaning);lia.
Qed.
Theorem hit_covered key expression active seen accumulated:
 FrontExprMeaning names levels lists graph key expression->HandleAbove expression active->
 HandleFinished active seen accumulated->In key seen->Covered expression accumulated.
Proof.
 intros Meaning Above Ready Seen;apply Ready with(key:=key);[exact Seen|exact Meaning|intro Active;specialize(Above key expression Active Meaning);lia].
Qed.
End Meaning.
End AguaLHoistHandleCoverageState.
Print Assumptions AguaLHoistHandleCoverageState.finish_parent.
