(** Outside-class seed traversal records the actual derived container
    frames and their constructor normal forms. Seed syntax conditions are
    kept explicit here for discharge by the checked class-seed builder. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceScopes
  NestedPosDeriv NestedPosRecords NestedFieldDerivation NestedRunDerivation NestedContainerDerivation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSeedDerivation.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Input ctx(key:NestKey)(np:nat):Prop:=
  np=length(keyArgs key) /\Name_mem(keyName key)(ctxNames ctx)=false /\keyName key<>quotName /\
  (exists cs,nestContainer ctx(keyName key)=Some(length(keyArgs key),cs)) /\
  Forall(SourceFrame.Frame(hiAt ctx 0))(keyArgs key) /\Forall(SeedLeaves ctx)(keyArgs key).
Section Extraction.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis root:RootOk ctx.
Hypothesis normal:forall d e w,opWhnf ops env d e=ret w->SourceFrame.Frame d e->SourceFrame.Frame d w.
Theorem single:forall fuel key np ni ty st kind out,Input ctx key np->
  nestInstType ctx(hiAt ctx 0)key=ret(ni,ty)->
  nestContKey ctx ops env(nestPos ops env ctx fuel)[]0(keyName key)(keyLevels key)(keyArgs key)np ty st=ret(kind,out)->
  NestedPosRecords.Cache ops env ctx st->NestedPosRecords.Cache ops env ctx out /\exists trees,
    PosD ops env ctx(seed key)trees /\NestedPosRecords.NodesIn ops env ctx st out trees.
Proof.
  intros fuel[n us ds]np ni ty st kind out[count[outside[nonquot[[cs container][frames leaves]]]]]checked run cached.
  cbn[keyName keyLevels keyArgs]in *;subst np.
  assert(params:rootParams ctx ds=true).
  { apply forallb_forall;intros x hx;apply Nat.leb_le.
    exact(SourceFrame.wscoped_range _ _(proj1(proj1(Forall_forall _ _)frames x hx))). }
  destruct(NestedContainerDerivation.key ops env ctx(nestPos ops env ctx fuel)scopes lookup
    (NestedRunDerivation.run ops env ctx scopes lookup root normal fuel)[]0 n us ds ty ni cs st kind out
    run outside nonquot container checked frames ltac:(intros i h impossible;destruct i;discriminate)cached)
    as[kind_eq[out_cache[grp[children[member[fresh_head[positive[records nodes]]]]]]]].
  unfold nestWalkStack in positive,records;rewrite params in positive,records.
  split;[exact out_cache|exists[node[][](mkNestKey n us ds)grp children];split].
  - eapply pos_seed;[exact outside|exact nonquot|exact container| | | |exact member|exact positive].
    + intros x hx;destruct(proj1(Forall_forall _ _)frames x hx)as[hw[hb hl]];split;[exact hb|exact(SourceFrame.wscoped_range _ _ hw)].
    + intros x hx;exact(proj1(proj1(Forall_forall _ _)frames x hx)).
    + intros x hx;exact(proj1(Forall_forall _ _)leaves x hx).
  - exact(NestedPosRecords.nodes_walked ops env ctx st out children[][](mkNestKey n us ds)grp nodes records).
Qed.
Theorem seeds:forall seeds st out,Forall(fun q=>Input ctx(fst q)(snd q))seeds->
  nestSeeds ops env ctx seeds st=ret out->NestedPosRecords.Cache ops env ctx st->
  NestedPosRecords.Cache ops env ctx out /\exists forests,
    Forall2(fun q trees=>PosD ops env ctx(seed(fst q))trees)seeds forests /\
    NestedPosRecords.NodesIn ops env ctx st out(concat forests).
Proof.
  induction seeds as[|[key np]seeds ih];intros st out inputs run cached.
  - cbn[nestSeeds]in run;inversion run;subst out;split;[exact cached|exists[];split;[constructor|]].
    apply NestedPosRecords.nodes_nil;reflexivity.
  - inversion inputs as[|? ? input rest];subst;cbn[nestSeeds]in run.
    apply bind_ok in run as[[ni ty][checked run]];apply bind_ok in run as[[kind mid][key_run tail]].
    destruct(single _ key np ni ty st kind mid input checked key_run cached)as[mid_cache[trees[derived records]]].
    destruct(ih mid out rest tail mid_cache)as[out_cache[forests[forest_deriv later]]].
    split;[exact out_cache|exists(trees::forests);split;[constructor;assumption|]].
    exact(NestedPosRecords.nodes_trans ops env ctx st mid out trees(concat forests)records later).
Qed.
End Extraction.
End NestedSeedDerivation.
Print Assumptions NestedSeedDerivation.seeds.
