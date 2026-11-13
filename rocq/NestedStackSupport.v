(** Raw name support for actual ancestor annotations. The support is
    obtained from stored former types and the actual key arguments;
    it does not rely on the semantic value of an annotation. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenTyping FlatTeleAcc
  SourceVariableBindings SourceStackBindings NestedPosDeriv SourceResolveSyntax
  CrestNameSupport NestedIndexSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStackSupport.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Args env xs:=Forall(SourceResolveSyntax.R env)xs.
Definition Stack env hs:=Forall(fun h=>Args env(keyArgs(holeKey h)))hs.
Section Support.
Variables(env:Env)(ctx:NestCtx).
Hypothesis types:forall n ci,ctxFind ctx n=Some ci->SourceResolveSyntax.R env(cv_type(toConstantVal ci)).
Lemma hole:forall h,Args env(keyArgs(holeKey h))->SourceResolveSyntax.R env(SourceStackBindings.holeType ctx h).
Proof.
  intros h args;unfold SourceStackBindings.holeType.
  destruct(ctxFind ctx(keyName(holeKey h)))as[ci|]eqn:found;[destruct ci|];try reflexivity.
  destruct(instPisWith(keyArgs(holeKey h))(instantiateLevels(cv_lparams val)(keyLevels(holeKey h))(cv_type val)))as[ty|]eqn:opened;[|reflexivity].
  eapply CrestNameSupport.instPis;[exact opened|rewrite SourceResolveSyntax.levels;exact(types _ _ found)|].
  apply forallb_forall;intros a inside;exact(proj1(Forall_forall _ _)args a inside).
Qed.
Lemma instantiated:forall hi us ds grp,
  (forall p,In p grp->exists ni,nestInstType ctx hi(mkNestKey(fst p)us ds)=ret(ni,snd p))->
  Args env ds->Forall(fun p=>SourceResolveSyntax.R env(snd p))grp.
Proof.
  intros hi us ds grp instances args;apply Forall_forall;intros p inside.
  destruct(instances p inside)as[ni run].
  destruct(NestedIndexSyntax.checked ctx hi _ ni(snd p)run)as[cv[caps[s[found[arity[strip[opened rest]]]]]]].
  eapply CrestNameSupport.instPis;[exact opened|rewrite SourceResolveSyntax.levels;exact(types _ _ found)|].
  apply forallb_forall;intros a member;exact(proj1(Forall_forall _ _)args a member).
Qed.
Lemma extend:forall hs,Stack env hs->forall hi,Args env(map fvarTypeD(SourceStackBindings.extend ctx hi hs)).
Proof.
  intros hs supported;induction supported as[|h hs head rest ih];intro hi;[constructor|].
  cbn[SourceStackBindings.extend map fvarTypeD];constructor;[apply hole;exact head|apply ih].
Qed.
Theorem annotations:forall root prog,Args env(map fvarTypeD root)->Stack env prog->
  Args env(map fvarTypeD(SourceStackBindings.vars ctx root prog)).
Proof.
  intros root prog roots stack;unfold SourceStackBindings.vars;rewrite map_app;apply Forall_app;split;[exact roots|].
  apply extend;apply Forall_rev;exact stack.
Qed.
End Support.
Lemma holes:forall env hi grp,Forall(fun p=>SourceResolveSyntax.R env(snd p))grp->Args env(grpHoles hi grp).
Proof.
  intros env hi grp supported;apply Forall_forall;intros a inside.
  unfold grpHoles,mapIdx in inside;apply in_map_iff in inside as[[i p][<- member]].
  apply in_combine_r in member;exact(proj1(Forall_forall _ _)supported p member).
Qed.
Lemma news:forall env us ds hi grp,Args env ds->Stack env(grpNews us ds hi grp).
Proof.
  intros env us ds hi grp args;apply Forall_forall;intros h inside.
  unfold grpNews in inside;apply in_map_iff in inside as[p[<- member]];exact args.
Qed.
Lemma close:forall e env d k,SourceResolveSyntax.R env e->SourceResolveSyntax.R env(closeN d k e).
Proof.
  induction e;intros env d k supported;cbn[closeN SourceResolveSyntax.R constsResolve]in *;try reflexivity;try exact supported.
  - apply andb_true_iff in supported as[a b];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in supported as[a b];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in supported as[a b];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in supported as[ab c];apply andb_true_iff in ab as[a b];apply andb_true_iff;split;[apply andb_true_iff;split;[apply IHe1|apply IHe2]|apply IHe3];assumption.
  - apply andb_true_iff in supported as[nm a];apply andb_true_iff;split;[exact nm|apply IHe;exact a].
Qed.
Lemma fields:forall env xs,Args env xs->forall hi,Args env(FlatTelescopeAccessibility.readFields hi xs).
Proof.
  intros env xs supported;induction supported as[|a xs head rest ih];intro hi;[constructor|].
  cbn[FlatTelescopeAccessibility.readFields];constructor;[unfold OpenTyping.readAt;apply close;exact head|apply ih].
Qed.
Theorem context:forall env vars,Args env(map fvarTypeD vars)->Args env(SourceVariableBindings.ContextOf vars).
Proof. intros env vars supported;unfold SourceVariableBindings.ContextOf;apply Forall_rev;apply fields;exact supported. Qed.
End NestedStackSupport.
Print Assumptions NestedStackSupport.annotations.
Print Assumptions NestedStackSupport.context.
