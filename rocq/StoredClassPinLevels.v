(** Universe support for the exact returned recursor row follows from
    its executed type loop and generated rule loop. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping
  GeneratedClassLevels BlockRecursorFacts RecursorBatchFacts.
Import ListNotations.
Unset Implicit Arguments.
Module StoredClassPinLevels.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Theorem checked:forall ops envT envR g k rcs incoming classes generated recOf out,
  classRecTysOk ops envT g k rcs incoming classes=ret generated->
  classRecsRulesOk ops envT envR g recOf generated classes=ret out->
  forall i cv major rhss,nth_error out i=Some(cv,(major,rhss))->
  Forall(fun u=>Level_allParamsDefined(cv_lparams cv)u=true)(majorLevels major) /\
  forall d,Forall(fun a=>allLevelParamsDefined(cv_lparams cv)(readAt d a)=true)(majorArgs major).
Proof.
  intros ops envT envR g k rcs incoming classes generated recOf out types rules i cv major rhss selected.
  destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _ types rules)as[_[_ aligned]].
  destruct(aligned i cv major rhss selected)as[rc[vi[c[_[_[checked ->]]]]]].
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ checked)as[_[_[_[_[_[generatedType[constant _]]]]]]].
  exact(GeneratedClassLevels.generated g c(cv_type cv)(cv_lparams cv)generatedType
    (proj1(proj2(proj2(proj2(proj2(proj2 constant))))))).
Qed.
End StoredClassPinLevels.
Print Assumptions StoredClassPinLevels.checked.
