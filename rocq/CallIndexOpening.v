(** K53's checked index comparison survives opening both telescopes.
    The bound variables are replaced at the same coordinates, so their
    annotations need not be syntactically equal. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecursor BlockRecCheck
  ReplacementSpines CanonicalHoleSyntax CallSubstitutionSyntax CallHeadOpening.
Import ListNotations.
Unset Implicit Arguments.
Module CallIndexOpening.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Definition Indices np e e':Prop:=
  (exists n us,getAppFn e=EConst n us) /\(exists n us,getAppFn e'=EConst n us) /\
  map eraseFVarTys(skipn np(getAppArgs e))=map eraseFVarTys(skipn np(getAppArgs e')).
Lemma instantiate_args:forall e n us,getAppFn e=EConst n us->forall v k,
  getAppArgs(instantiate1 e v k)=map(fun a=>instantiate1 a v k)(getAppArgs e).
Proof.
  intros e n us head v k;rewrite <-(mkAppN_getApp e)at 1;rewrite CallHeadOpening.instantiate_apps,head.
  cbn[instantiate1];rewrite ReplacementSpines.getAppArgs_apps;reflexivity.
Qed.
Lemma map_instantiate:forall xs v k,
  map eraseFVarTys(map(fun a=>instantiate1 a v k)xs)=
  map(fun a=>instantiate1 a(eraseFVarTys v)k)(map eraseFVarTys xs).
Proof. induction xs;intros;cbn[map];[reflexivity|rewrite CanonicalHoleSyntax.erased_instantiate,IHxs;reflexivity]. Qed.
Lemma instantiate_indices:forall np e e',Indices np e e'->forall v v' k,ErasedEq v v'->
  Indices np(instantiate1 e v k)(instantiate1 e' v' k).
Proof.
  intros np e e'[[n[us head]][[n'[us' head']]indices]]v v' k same.
  split;[exists n,us;exact(proj1(CallHeadOpening.instantiate_head e n us head v k))|split].
  - exists n',us';exact(proj1(CallHeadOpening.instantiate_head e' n' us' head' v' k)).
  - rewrite(instantiate_args e n us head),(instantiate_args e' n' us' head').
    rewrite !skipn_map,!map_instantiate;unfold ErasedEq in same;rewrite same,indices;reflexivity.
Qed.
Fixpoint Tied(n np:nat)(e e':Expr):Prop:=match n with
  |0=>Indices np e e'
  |S n=>match e,e' with EForall _ body,EForall _ body'=>Tied n np body body'|_,_=>False end
  end.
Lemma strips:forall n np e e' tele tele' leaf leaf',
  InductiveBlocks.stripPis n e=Some(tele,leaf)->InductiveBlocks.stripPis n e'=Some(tele',leaf')->
  Indices np leaf leaf'->Tied n np e e'.
Proof.
  induction n;intros np e e' tele tele' leaf leaf' run run' tied.
  - cbn[InductiveBlocks.stripPis]in run,run';inversion run;inversion run';subst;exact tied.
  - destruct e;try discriminate;destruct e';try discriminate.
    cbn[InductiveBlocks.stripPis]in run,run'.
    destruct(InductiveBlocks.stripPis n e2)as[[ds last]|]eqn:rest;try discriminate.
    destruct(InductiveBlocks.stripPis n e'2)as[[ds' last']|]eqn:rest';try discriminate.
    inversion run;inversion run';subst;cbn[Tied];eapply IHn;eassumption.
Qed.
Lemma instantiate_tied:forall n np e e',Tied n np e e'->forall v v' k,ErasedEq v v'->
  Tied n np(instantiate1 e v k)(instantiate1 e' v' k).
Proof.
  induction n;intros np e e' tied v v' k same.
  - apply instantiate_indices;assumption.
  - destruct e;try contradiction;destruct e';try contradiction;cbn[instantiate1 Tied];eapply IHn;eassumption.
Qed.
Theorem opened:forall n np e e' D vs vs' leaf leaf',Tied n np e e'->
  openPisAtFvars n e D=Some(vs,leaf)->openPisAtFvars n e' D=Some(vs',leaf')->
  Indices np leaf leaf'.
Proof.
  induction n;intros np e e' D vs vs' leaf leaf' tied run run'.
  - cbn[openPisAtFvars]in run,run';inversion run;inversion run';subst;exact tied.
  - destruct e;try discriminate;destruct e';try discriminate.
    cbn[openPisAtFvars]in run,run'.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar D e1)0)(S D))as[[ws last]|]eqn:rest;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e'2(EFVar D e'1)0)(S D))as[[ws' last']|]eqn:rest';try discriminate.
    inversion run;inversion run';subst;eapply IHn;[|exact rest|exact rest'].
    apply instantiate_tied;[exact tied|reflexivity].
Qed.
End CallIndexOpening.
Print Assumptions CallIndexOpening.opened.
