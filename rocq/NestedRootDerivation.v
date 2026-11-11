(** The root constructor groups and every nested visit carry the full
    derivation and exact normal-form records through the actual root walk.
    Constructor closure and parameter/hole frames are syntax premises,
    supplied by the preceding accepted declaration checks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceScopes CachedStoredFrames
  NestCrestFrames NestStoredConstructors NestedPosDeriv NestedPosRecords NestedFieldDerivation
  NestedConstructorDerivation NestedRunDerivation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRootDerivation.
Import BlockInstallation BlockPositivity NestedPositivity.
Lemma crests:forall hi us ds names holes cs,length names=length holes->
  Forall(fun q=>NestStoredConstructors.Closed(fst q))cs->Forall(SourceFrame.Frame hi)(ds++holes)->
  NestedConstructorDerivation.CrestFrames hi us ds names holes cs.
Proof.
  intros hi us ds names holes cs lengths closed images cv nf member crest run.
  destruct(proj1(Forall_forall _ _)closed(cv,nf)member)as[hf hb];cbn[fst]in hf,hb.
  apply(NestCrestFrames.crest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))crest hi);
    [exact lengths| | |exact images|exact run].
  - pose proof(CachedStoredFrames.closed_levels 0(cv_lparams cv)us(cv_type cv)hf hb)as[hw _].
    pose proof(SourceFrame.wscoped_range _ _ hw);lia.
  - rewrite CachedStoredFrames.levels_bound;exact hb.
Qed.
Section Extraction.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis root:RootOk ctx.
Hypothesis normal:forall d e w,opWhnf ops env d e=ret w->SourceFrame.Frame d e->SourceFrame.Frame d w.
Definition Records tbl holes css:=forall cs,In cs css->NestedPosRecords.CtorsRec ops env ctx tbl[](hiAt ctx 0)
  (map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs.
Theorem groups:forall css holes st normals out,
  nestRoot ops env ctx holes css st=ret(normals,out)->
  length(ctxNames ctx)=length holes->
  Forall(Forall(fun q=>NestStoredConstructors.Closed(fst q)))css->
  Forall(SourceFrame.Frame(hiAt ctx 0))(ctxParams ctx++holes)->NestedPosRecords.Cache ops env ctx st->
  NestedPosRecords.Cache ops env ctx out /\Records(stateCtorNfs out)holes css /\exists forests,
    Forall2(fun cs trees=>PosD ops env ctx(ctors[](hiAt ctx 0)(map LParam(ctxLps ctx))
      (ctxParams ctx)(ctxNames ctx)holes cs)trees)css forests /\
    NestedPosRecords.NodesIn ops env ctx st out(concat forests).
Proof.
  induction css as[|cs css ih];intros holes st normals out run lengths closed images cached.
  - cbn[nestRoot]in run;inversion run;subst normals out;split;[exact cached|split].
    + intros cs impossible;contradiction.
    + exists[];split;[constructor|apply NestedPosRecords.nodes_nil;reflexivity].
  - inversion closed as[|? ? head_closed tail_closed];subst;cbn[nestRoot]in run.
    apply bind_ok in run as[[head mid][walk run]];apply bind_ok in run as[[tail final][later run]];inversion run;subst normals out.
    destruct(NestedConstructorDerivation.constructors ops env ctx(fun crest=>nestPos ops env ctx(whnfWalkFuel crest))
      (fun crest=>NestedRunDerivation.run ops env ctx scopes lookup root normal(whnfWalkFuel crest))cs[](hiAt ctx 0)
      (map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes st head mid walk ltac:(reflexivity)
      ltac:(intros i h impossible;destruct i;discriminate)
      (crests(hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs lengths head_closed images)cached)
      as[mid_cache[head_records[trees[head_deriv records]]]].
    destruct(ih holes mid tail final later lengths tail_closed images mid_cache)
      as[final_cache[tail_records[forests[tail_deriv further]]]].
    split;[exact final_cache|split].
    + intros group[<-|member].
      * apply(NestedPosRecords.ctors_mono ops env ctx(stateCtorNfs mid)(stateCtorNfs final));[|exact head_records].
        intros entry belongs;destruct(proj1 further)as[added equal];rewrite equal;apply in_app_iff;left;exact belongs.
      * exact(tail_records group member).
    + exists(trees::forests);split;[constructor;assumption|].
      exact(NestedPosRecords.nodes_trans ops env ctx st mid final trees(concat forests)records further).
Qed.
End Extraction.
End NestedRootDerivation.
Print Assumptions NestedRootDerivation.groups.
