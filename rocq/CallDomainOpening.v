(** The Pi domains selected by K53 determine the generated argument
    telescope up to erased annotations, regardless of the differing
    parameter expressions in the final recursive leaf. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecursor BlockRecCheck
  CallSubstitutionSyntax CanonicalHoleSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CallDomainOpening.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Fixpoint Shape n e:Prop:=match n with 0=>True|S n=>match e with EForall _ t=>Shape n t|_=>False end end.
Lemma strip_shape:forall n e ds leaf,InductiveBlocks.stripPis n e=Some(ds,leaf)->Shape n e.
Proof.
  induction n;intros e ds leaf run;[exact I|destruct e;try discriminate].
  cbn[InductiveBlocks.stripPis]in run;destruct(InductiveBlocks.stripPis n e2)as[[xs body]|]eqn:tail;try discriminate.
  cbn[Shape];eapply IHn;exact tail.
Qed.
Lemma instantiate_shape:forall n e,Shape n e->forall v k,Shape n(instantiate1 e v k).
Proof. induction n;intros e shape v k;[exact I|destruct e;try contradiction;cbn[Shape instantiate1];apply IHn;exact shape]. Qed.
Theorem exists_opening:forall n e,Shape n e->forall d,exists vs leaf,openPisAtFvars n e d=Some(vs,leaf).
Proof.
  induction n;intros e shape d;[exists[],e;reflexivity|destruct e;try contradiction].
  destruct(IHn(instantiate1 e2(EFVar d e1)0)(instantiate_shape n e2 shape (EFVar d e1) 0) (S d))as[vs[leaf run]].
  exists(EFVar d e1::vs),leaf;cbn[openPisAtFvars];rewrite run;reflexivity.
Qed.
Fixpoint Tied n e e':Prop:=match n with
  |0=>True|S n=>match e,e' with EForall a t,EForall a' t'=>ErasedEq a a' /\Tied n t t'|_,_=>False end end.
Lemma strips:forall n e e' ds ds' leaf leaf',InductiveBlocks.stripPis n e=Some(ds,leaf)->
  InductiveBlocks.stripPis n e'=Some(ds',leaf')->map eraseFVarTys ds=map eraseFVarTys ds'->Tied n e e'.
Proof.
  induction n;intros e e' ds ds' leaf leaf' run run' same;[exact I|].
  destruct e;try discriminate;destruct e';try discriminate;cbn[InductiveBlocks.stripPis]in run,run'.
  destruct(InductiveBlocks.stripPis n e2)as[[xs body]|]eqn:tail;try discriminate.
  destruct(InductiveBlocks.stripPis n e'2)as[[xs' body']|]eqn:tail';try discriminate.
  inversion run;inversion run';subst;cbn[map]in same;injection same as hd tl;split;[exact hd|eapply IHn;eassumption].
Qed.
Lemma instantiate_tied:forall n e e',Tied n e e'->forall v v' k,ErasedEq v v'->
  Tied n(instantiate1 e v k)(instantiate1 e' v' k).
Proof.
  induction n;intros e e' tied v v' k same;[exact I|].
  destruct e;try contradiction;destruct e';try contradiction;destruct tied as[hd tl];cbn[instantiate1 Tied];split.
  - unfold ErasedEq in *;rewrite !CanonicalHoleSyntax.erased_instantiate,hd,same;reflexivity.
  - eapply IHn;eassumption.
Qed.
Theorem opened:forall n e e' d vs vs' leaf leaf',Tied n e e'->
  openPisAtFvars n e d=Some(vs,leaf)->openPisAtFvars n e' d=Some(vs',leaf')->
  map eraseFVarTys(map fvarTypeD vs)=map eraseFVarTys(map fvarTypeD vs').
Proof.
  induction n;intros e e' d vs vs' leaf leaf' tied run run'.
  - inversion run;inversion run';reflexivity.
  - destruct e;try discriminate;destruct e';try discriminate;cbn[openPisAtFvars]in run,run'.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[xs body]|]eqn:tail;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e'2(EFVar d e'1)0)(S d))as[[xs' body']|]eqn:tail';try discriminate.
    inversion run;inversion run';subst;destruct tied as[hd tl];cbn[map fvarTypeD];f_equal;[exact hd|].
    eapply(IHn (instantiate1 e2(EFVar d e1)0)(instantiate1 e'2(EFVar d e'1)0));[apply instantiate_tied;[exact tl|reflexivity]|exact tail|exact tail'].
Qed.
End CallDomainOpening.
Print Assumptions CallDomainOpening.opened.
