(** Constructor references without visited-set pruning. Membership in this
    finite list is the dependency set that both traversals must discover. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceUsedConstants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceUsedConstantsReferences.
Fixpoint references(e:Expr):list Name:=match e with
 |EConst name _=>[name]
 |EProj name _ child=>name::references child
 |EFVar _ ty=>references ty
 |EApp a b|ELam a b|EForall a b=>references a++references b
 |ELet ty value body=>references ty++references value++references body
 |_=>[] end.
Fixpoint treeSize(e:Expr):nat:=match e with
 |EFVar _ child|EProj _ _ child=>S(treeSize child)
 |EApp a b|ELam a b|EForall a b=>S(treeSize a+treeSize b)
 |ELet ty value body=>S(treeSize ty+treeSize value+treeSize body)
 |_=>1 end.
Definition Covered e names:=incl(references e)names.
Definition Finished active seen names:=forall e,In e seen->~In e active->Covered e names.
Definition Above e active:=forall parent,In parent active->treeSize e<treeSize parent.
Theorem covered_mono e before after:incl before after->Covered e before->Covered e after.
Proof. intros Inclusion Cover name Member;apply Inclusion,Cover;exact Member. Qed.
Theorem finished_mono active seen before after:incl before after->Finished active seen before->Finished active seen after.
Proof. intros Inclusion Ready e Seen Outside;apply(covered_mono e before after Inclusion);apply Ready;assumption. Qed.
Theorem mark parent active seen names:Finished active seen names->Finished(parent::active)(parent::seen)names.
Proof.
 intros Ready e Seen Outside;destruct Seen as[Same|Seen];[subst e;exfalso;apply Outside;left;reflexivity|].
 apply Ready;[exact Seen|intro Active;apply Outside;right;exact Active].
Qed.
Theorem finish_parent parent active seen names:
 Finished(parent::active)seen names->Covered parent names->Finished active seen names.
Proof.
 intros Ready Parent e Seen Outside;destruct(SyntaxEquality.expr_eq_dec parent e)as[Same|Other];[subst e;exact Parent|].
 apply Ready;[exact Seen|intros[Same|Active];[apply Other;exact Same|apply Outside;exact Active]].
Qed.
Theorem above_child parent child active:
 treeSize child<treeSize parent->Above parent active->Above child(parent::active).
Proof. intros Smaller Large old[Same|Old];[subst old;exact Smaller|specialize(Large old Old);lia]. Qed.
Theorem hit_covered e active seen names:
 Above e active->Finished active seen names->In e seen->Covered e names.
Proof. intros Large Ready Seen;apply Ready;[exact Seen|intro Active;specialize(Large e Active);lia]. Qed.
Theorem accumulator e seen names:incl names(snd(SourceUsedConstants.go seen names e)).
Proof.
 destruct(SourceUsedConstants.accumulator e seen names)as[added Added];rewrite Added.
 intros name Member;apply in_or_app;left;exact Member.
Qed.
End SourceUsedConstantsReferences.
Print Assumptions SourceUsedConstantsReferences.finish_parent.
