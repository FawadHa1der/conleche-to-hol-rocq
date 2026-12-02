(** Marking a node before visiting its children is accounted for by an
    explicit active-ancestor set. Ancestors cannot be mistaken for children. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SyntaxEquality SourceUsedConstants SourceUsedConstantsReferences.
Import ListNotations SourceUsedConstants SourceUsedConstantsReferences.
Unset Implicit Arguments.
Module SourceUsedConstantsCoverage.
Lemma names_append (names:list Name)(name:Name):incl names(names++[name]).
Proof. intros old Member;apply in_or_app;left;exact Member. Qed.
Lemma name_added (names:list Name)(name:Name):In name(names++[name]).
Proof. apply in_or_app;right;left;reflexivity. Qed.
Theorem complete e:forall active seen names,
 Above e active->Finished active seen names->
 Finished active(fst(go seen names e))(snd(go seen names e))/\Covered e(snd(go seen names e)).
Proof.
 induction e as[i|i ty IH|level|name levels|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb c IHc|literal|name index child IH];
 intros active seen names Large Ready;cbn[go];destruct(in_dec expr_eq_dec _ seen)as[Hit|Miss].
 all:try(split;[exact Ready|eapply hit_covered;[exact Large|exact Ready|exact Hit]]).
 - assert(Cover:Covered(EBVar i)names)by(intros n Member;inversion Member).
   split;[apply(finish_parent _ _ _ _ (mark _ _ _ _ Ready)Cover)|exact Cover].
 - destruct(IH(EFVar i ty::active)(EFVar i ty::seen)names
     ltac:(apply above_child;[cbn[treeSize];lia|exact Large])(mark _ _ _ _ Ready))as[Done Cover].
   destruct(go(EFVar i ty::seen)names ty)as[visited found]eqn:Run;cbn[fst snd]in Done,Cover|-*.
   split;[apply(finish_parent _ _ _ _ Done);exact Cover|exact Cover].
 - assert(Cover:Covered(ESort level)names)by(intros n Member;inversion Member).
   split;[apply(finish_parent _ _ _ _ (mark _ _ _ _ Ready)Cover)|exact Cover].
 - assert(Cover:Covered(EConst name levels)(names++[name])).
   { intros n Member;destruct Member as[Same|False];[subst n;apply name_added|contradiction]. }
   split;[apply(finish_parent _ _ _ _ (finished_mono _ _ _ _ (names_append names name)(mark _ _ _ _ Ready))Cover)|exact Cover].
 - destruct(IHa(EApp a b::active)(EApp a b::seen)names
     ltac:(apply above_child;[cbn[treeSize];lia|exact Large])(mark _ _ _ _ Ready))as[DoneA CoverA].
   destruct(go(EApp a b::seen)names a)as[seenA namesA]eqn:RunA;cbn[fst snd]in DoneA,CoverA|-*.
   destruct(IHb(EApp a b::active)seenA namesA ltac:(apply above_child;[cbn[treeSize];lia|exact Large])DoneA)as[DoneB CoverB].
   pose proof(accumulator b seenA namesA)as Grow;destruct(go seenA namesA b)as[seenB namesB]eqn:RunB;cbn[fst snd]in DoneB,CoverB,Grow|-*.
   assert(Cover:Covered(EApp a b)namesB).
   { intros n Member;apply in_app_or in Member;destruct Member as[Left|Right];[apply Grow,CoverA;exact Left|apply CoverB;exact Right]. }
   split;[exact(finish_parent _ _ _ _ DoneB Cover)|exact Cover].
 - destruct(IHa(ELam a b::active)(ELam a b::seen)names
     ltac:(apply above_child;[cbn[treeSize];lia|exact Large])(mark _ _ _ _ Ready))as[DoneA CoverA].
   destruct(go(ELam a b::seen)names a)as[seenA namesA]eqn:RunA;cbn[fst snd]in DoneA,CoverA|-*.
   destruct(IHb(ELam a b::active)seenA namesA ltac:(apply above_child;[cbn[treeSize];lia|exact Large])DoneA)as[DoneB CoverB].
   pose proof(accumulator b seenA namesA)as Grow;destruct(go seenA namesA b)as[seenB namesB]eqn:RunB;cbn[fst snd]in DoneB,CoverB,Grow|-*.
   assert(Cover:Covered(ELam a b)namesB).
   { intros n Member;apply in_app_or in Member;destruct Member as[Left|Right];[apply Grow,CoverA;exact Left|apply CoverB;exact Right]. }
   split;[exact(finish_parent _ _ _ _ DoneB Cover)|exact Cover].
 - destruct(IHa(EForall a b::active)(EForall a b::seen)names
     ltac:(apply above_child;[cbn[treeSize];lia|exact Large])(mark _ _ _ _ Ready))as[DoneA CoverA].
   destruct(go(EForall a b::seen)names a)as[seenA namesA]eqn:RunA;cbn[fst snd]in DoneA,CoverA|-*.
   destruct(IHb(EForall a b::active)seenA namesA ltac:(apply above_child;[cbn[treeSize];lia|exact Large])DoneA)as[DoneB CoverB].
   pose proof(accumulator b seenA namesA)as Grow;destruct(go seenA namesA b)as[seenB namesB]eqn:RunB;cbn[fst snd]in DoneB,CoverB,Grow|-*.
   assert(Cover:Covered(EForall a b)namesB).
   { intros n Member;apply in_app_or in Member;destruct Member as[Left|Right];[apply Grow,CoverA;exact Left|apply CoverB;exact Right]. }
   split;[exact(finish_parent _ _ _ _ DoneB Cover)|exact Cover].
 - destruct(IHa(ELet a b c::active)(ELet a b c::seen)names
     ltac:(apply above_child;[cbn[treeSize];lia|exact Large])(mark _ _ _ _ Ready))as[DoneA CoverA].
   destruct(go(ELet a b c::seen)names a)as[seenA namesA]eqn:RunA;cbn[fst snd]in DoneA,CoverA|-*.
   destruct(IHb(ELet a b c::active)seenA namesA ltac:(apply above_child;[cbn[treeSize];lia|exact Large])DoneA)as[DoneB CoverB].
   pose proof(accumulator b seenA namesA)as GrowB;destruct(go seenA namesA b)as[seenB namesB]eqn:RunB;cbn[fst snd]in DoneB,CoverB,GrowB|-*.
   destruct(IHc(ELet a b c::active)seenB namesB ltac:(apply above_child;[cbn[treeSize];lia|exact Large])DoneB)as[DoneC CoverC].
   pose proof(accumulator c seenB namesB)as GrowC;destruct(go seenB namesB c)as[seenC namesC]eqn:RunC;cbn[fst snd]in DoneC,CoverC,GrowC|-*.
   assert(Cover:Covered(ELet a b c)namesC).
   { intros n Member;apply in_app_or in Member;destruct Member as[First|Rest];[apply GrowC,GrowB,CoverA;exact First|].
     apply in_app_or in Rest;destruct Rest as[Second|Third];[apply GrowC,CoverB;exact Second|apply CoverC;exact Third]. }
   split;[exact(finish_parent _ _ _ _ DoneC Cover)|exact Cover].
 - assert(Cover:Covered(ELit literal)names)by(intros n Member;inversion Member).
   split;[apply(finish_parent _ _ _ _ (mark _ _ _ _ Ready)Cover)|exact Cover].
 - destruct(IH(EProj name index child::active)(EProj name index child::seen)(names++[name])
     ltac:(apply above_child;[cbn[treeSize];lia|exact Large])
     (finished_mono _ _ _ _ (names_append names name)(mark _ _ _ _ Ready)))as[Done CoverChild].
   pose proof(accumulator child(EProj name index child::seen)(names++[name]))as Grow.
   destruct(go(EProj name index child::seen)(names++[name])child)as[visited found]eqn:Run;cbn[fst snd]in Done,CoverChild,Grow|-*.
   assert(Cover:Covered(EProj name index child)found).
   { intros n Member;destruct Member as[Same|Rest];[subst n;apply Grow,name_added|apply CoverChild;exact Rest]. }
   split;[exact(finish_parent _ _ _ _ Done Cover)|exact Cover].
Qed.
Theorem from_empty e:Covered e(snd(go[][]e)).
Proof. apply(proj2(complete e[][][]ltac:(intros parent Member;contradiction)ltac:(intros old Member;contradiction))). Qed.
End SourceUsedConstantsCoverage.
Print Assumptions SourceUsedConstantsCoverage.from_empty.
