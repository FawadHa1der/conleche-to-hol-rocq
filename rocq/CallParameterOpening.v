(** Actual class parameter guards make the K53 prefix independent of
    its surrounding Pi binders. Reopening therefore preserves the exact
    targetClassMatch run, including the universe/defeq comparison. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck ClassComparisonRun
  ClassFieldFacts RestoredTelescopeSyntax CallHeadOpening CallIndexOpening.
Import ListNotations.
Unset Implicit Arguments.
Module CallParameterOpening.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma class_closed:forall ops env p tys pfvs us ds lvls es,
  targetClassMatch ops env p tys pfvs us ds lvls es=ret true->Forall(fun e=>bvarBound e=0)es.
Proof.
  intros ops env p tys pfvs us ds lvls es run;pose proof(ClassComparisonRun.class_pairs _ _ _ _ _ _ _ _ _ run)as pairs.
  clear run;induction pairs;[constructor|constructor;[exact(proj1(proj2 H))|exact IHpairs]].
Qed.
Lemma instantiate_prefix:forall e n us np pre,getAppFn e=EConst n us->firstn np(getAppArgs e)=pre->
  Forall(fun e=>bvarBound e=0)pre->forall v k,firstn np(getAppArgs(instantiate1 e v k))=pre.
Proof.
  intros e n us np pre head prefix closed v k;rewrite(CallIndexOpening.instantiate_args e n us head),firstn_map,prefix.
  clear prefix head;induction closed;cbn[map];[reflexivity|rewrite RestoredTelescopeSyntax.instantiate1_closed by lia;rewrite IHclosed;reflexivity].
Qed.
Fixpoint Tail(n np:nat)(e:Expr)(name:Name)(us:list Level)(pre:list Expr):Prop:=match n with
  |0=>getAppFn e=EConst name us /\firstn np(getAppArgs e)=pre
  |S n=>match e with EForall _ body=>Tail n np body name us pre|_=>False end end.
Lemma strip_tail:forall n np e tele leaf,InductiveBlocks.stripPis n e=Some(tele,leaf)->
  forall name us,getAppFn leaf=EConst name us->Tail n np e name us(firstn np(getAppArgs leaf)).
Proof.
  induction n;intros np e tele leaf run name us head.
  - cbn[InductiveBlocks.stripPis]in run;inversion run;subst;split;[exact head|reflexivity].
  - destruct e;try discriminate;cbn[InductiveBlocks.stripPis]in run.
    destruct(InductiveBlocks.stripPis n e2)as[[ds last]|]eqn:rest;try discriminate.
    inversion run;subst;cbn[Tail];eapply IHn;eassumption.
Qed.
Lemma instantiate_tail:forall n np e name us pre,Tail n np e name us pre->
  Forall(fun e=>bvarBound e=0)pre->forall v k,Tail n np(instantiate1 e v k)name us pre.
Proof.
  induction n;intros np e name us pre tail closed v k.
  - destruct tail as[head prefix];split;[exact(proj1(CallHeadOpening.instantiate_head e name us head v k))|eapply instantiate_prefix;eassumption].
  - destruct e;try contradiction;cbn[Tail instantiate1];eapply IHn;eassumption.
Qed.
Theorem opened:forall n np e name us pre,Tail n np e name us pre->Forall(fun e=>bvarBound e=0)pre->
  forall D vs leaf,openPisAtFvars n e D=Some(vs,leaf)->firstn np(getAppArgs leaf)=pre.
Proof.
  induction n;intros np e name us pre tail closed D vs leaf run.
  - cbn[openPisAtFvars]in run;inversion run;subst;exact(proj2 tail).
  - destruct e;try discriminate;cbn[openPisAtFvars]in run.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar D e1)0)(S D))as[[ws last]|]eqn:rest;try discriminate.
    inversion run;subst;eapply IHn;[eapply instantiate_tail;[exact tail|exact closed]|exact closed|exact rest].
Qed.
Theorem checked:forall ops env p tys mc tele major field,
  targetK53 ops env p tys mc tele major field=ret true->forall D vs leaf,
  openPisAtFvars(length tele)field D=Some(vs,leaf)->
  exists n us lvls,getAppFn leaf=EConst n us /\getAppFn major=EConst n lvls /\
    targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
      (firstn(majorNumParams mc)(getAppArgs leaf))=ret true.
Proof.
  intros ops env p tys mc tele major field accepted D vs leaf run.
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ accepted)
    as[tele'[raw[n[us[lvls[strip[head[majorhead[domains[arity[indices[occurs matched]]]]]]]]]]]].
  pose proof(class_closed _ _ _ _ _ _ _ _ _ matched)as closed.
  pose proof(opened _ _ _ _ _ _(strip_tail _ _ _ _ _ strip n us head)closed D vs leaf run)as prefix.
  exists n,us,lvls;split;[exact(proj1(CallHeadOpening.checked _ _ _ _ _ _ _ _ _ strip head run))|split;[exact majorhead|rewrite prefix;exact matched]].
Qed.
End CallParameterOpening.
Print Assumptions CallParameterOpening.checked.
