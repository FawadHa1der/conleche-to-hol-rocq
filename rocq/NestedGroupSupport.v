(** A reached group's executable constructor extraction preserves raw
    declaration support. Its generated crest uses only the already
    supported key arguments and the actual supported group holes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity NestedPosDeriv
  SourceResolveSyntax CrestNameSupport NestedStackSupport.
Import ListNotations.
Unset Implicit Arguments.
Module NestedGroupSupport.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Group.
Variables(env:Env)(ctx:NestCtx).
Hypothesis types:forall n ci,ctxFind ctx n=Some ci->SourceResolveSyntax.R env(cv_type(toConstantVal ci)).
Lemma entry:forall n ci raw,nestCtorEntry n ci=Some raw->fst raw=toConstantVal ci.
Proof.
  intros n ci raw run;destruct ci;try discriminate;unfold nestCtorEntry in run.
  match type of run with context[InductiveBlocks.stripPis ?k ?ty]=>destruct(InductiveBlocks.stripPis k ty)as[[args body]|]end;try discriminate.
  destruct(getAppFn body);try discriminate;destruct(Name_eqb n0 n);try discriminate;inversion run;reflexivity.
Qed.
Lemma filtered:forall n names,Forall(fun raw=>SourceResolveSyntax.R env(cv_type(fst raw)))
  (filterMap(fun c=>optionBind(ctxFind ctx c)(nestCtorEntry n))names).
Proof.
  intros n names;induction names as[|name names ih];[constructor|].
  cbn[filterMap];destruct(ctxFind ctx name)as[ci|]eqn:found;cbn[optionBind];[|exact ih].
  destruct(nestCtorEntry n ci)as[raw|]eqn:converted;[|exact ih].
  constructor;[rewrite(entry n ci raw converted);exact(types name ci found)|exact ih].
Qed.
Lemma container:forall n np cs,nestContainer ctx n=Some(np,cs)->
  Forall(fun x=>SourceResolveSyntax.R env(cv_type(fst x)))cs.
Proof.
  intros n np cs run;unfold nestContainer in run.
  destruct(ctxFind ctx n)as[ci|];[destruct ci|];try discriminate.
  pose proof(filtered n(caps_ctors caps))as supported.
  destruct(filterMap(fun c=>optionBind(ctxFind ctx c)(nestCtorEntry n))(caps_ctors caps))as[|[cv[params fields]]rest];
    inversion run;subst;[constructor|].
  apply Forall_forall;intros x inside;change(In x(map(fun c:ConstantVal*(nat*nat)=>(fst c,snd(snd c)))((cv,(np,fields))::rest)))in inside;apply in_map_iff in inside as[raw[<- member]].
  exact(proj1(Forall_forall _ _)supported raw member).
Qed.
Lemma group:forall names np cs,groupCtors ctx np names=Some cs->
  Forall(fun x=>SourceResolveSyntax.R env(cv_type(fst x)))cs.
Proof.
  intros names;induction names as[|n names ih];intros np cs run;[inversion run;constructor|].
  cbn[groupCtors]in run;destruct(nestContainer ctx n)as[[params ctors]|]eqn:found;try discriminate.
  destruct((params=?np)||(length ctors=?0));try discriminate.
  destruct(groupCtors ctx np names)as[rest|]eqn:tail;try discriminate;inversion run;subst cs.
  apply Forall_app;split;[exact(container n params ctors found)|exact(ih np rest tail)].
Qed.
Theorem crest:forall (prog:list NestHole) us ds grp cs,
  (forall p,In p grp->exists ni,nestInstType ctx(hiAt ctx(length prog))(mkNestKey(fst p)us ds)=ret(ni,snd p))->
  groupCtors ctx(length ds)(map fst grp)=Some cs->NestedStackSupport.Args env ds->
  forall cv nf crest,In(cv,nf)cs->
  nestCrest(map fst grp)us ds(grpHoles(hiAt ctx(length prog))grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  SourceResolveSyntax.R env crest.
Proof.
  intros prog us ds grp cs instances collected args cv nf crest inside run.
  eapply CrestNameSupport.crest;[exact run|rewrite SourceResolveSyntax.levels;exact(proj1(Forall_forall _ _)(group _ _ _ collected)(cv,nf)inside)|].
  apply forallb_forall;intros a member;apply in_app_iff in member as[member|member].
  - exact(proj1(Forall_forall _ _)args a member).
  - exact(proj1(Forall_forall _ _)(NestedStackSupport.holes env _ grp
      (NestedStackSupport.instantiated env ctx types _ us ds grp instances args))a member).
Qed.
End Group.
End NestedGroupSupport.
Print Assumptions NestedGroupSupport.crest.
