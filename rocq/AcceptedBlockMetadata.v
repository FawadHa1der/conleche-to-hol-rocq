(** Raw recognition and accepted former installation determine exact
    member/constructor universe metadata and source arities. These facts
    depend on actual records and lookups, independently of a semantic kit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockShapeMetadata
  FormerCheckFacts FormerLookupFacts BlockHoleFacts ConstructorGroupFacts.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedBlockMetadata.
Import BlockInstallation BlockPositivity.
Lemma combine_left:forall A B(xs:list A)(ys:list B)x y,In(x,y)(combine xs ys)->In x xs.
Proof. intros A B xs;induction xs;intros[|b ys]x y h;try contradiction;destruct h as[he|he];[inversion he;left;reflexivity|right;apply(IHxs ys x y he)]. Qed.
Lemma combine_nth_inv:forall A B(xs:list A)(ys:list B)m x y,nth_error(combine xs ys)m=Some(x,y)->
  nth_error xs m=Some x /\nth_error ys m=Some y.
Proof.
  intros A B xs;induction xs;intros[|b ys][|m]x y h;try discriminate.
  - inversion h;auto.
  - exact(IHxs ys m x y h).
Qed.
Section Metadata.
Variables(ops:CheckerOps)(env0 env1:Env)(np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)
  (isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run). Qed.
Lemma same_members:InductiveBlocks.bs_members p=InductiveBlocks.bs_members rawp.
Proof. exact(proj1(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run))). Qed.
Lemma same_levels:ctxLps ctx=InductiveBlocks.blockLps rawp.
Proof.
  rewrite(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)));unfold InductiveBlocks.blockLps;rewrite same_members;reflexivity.
Qed.
Theorem former_levels:forall m cv,nth_error cvs m=Some cv->cv_lparams cv=ctxLps ctx.
Proof.
  intros m cv hm;destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))m cv hm)as[ms[hms[hr rest]]].
  rewrite(proj1(proj2(checkBlockTele_shape _ _ _ _ _ _ hr))),same_levels;
    apply(proj1(BlockShapeMetadata.shape _ _ _ shape_run));eapply nth_error_In;exact hms.
Qed.
Theorem former_lookup:forall m cv,nth_error cvs m=Some cv->
  Env_find env1(cv_name cv)=Some(CIInd cv(InductiveBlocks.blockCapsAt p m isRec)).
Proof.
  intros m cv hm;destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ block_run)as[a[rest[b[s[qs[h1[h2[h3[h4[h5[h6 he]]]]]]]]]]].
  rewrite he;exact(FormerLookupFacts.lookup cvs p isRec 0 env0 ltac:(rewrite names;exact unique)m cv hm).
Qed.
Theorem metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\cv_lparams(toConstantVal ci)=ctxLps ctx.
Proof.
  intros m name hm;rewrite <-names,nth_error_map in hm;destruct(nth_error cvs m)as[cv|]eqn:hc;try discriminate;inversion hm;subst name.
  exists(CIInd cv(InductiveBlocks.blockCapsAt p m isRec));split;[exact(former_lookup m cv hc)|exact(former_levels m cv hc)].
Qed.
Theorem arity:forall ids,(forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv)->
  forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Proof.
  intros ids hi m name hm;rewrite <-names,nth_error_map in hm;destruct(nth_error cvs m)as[cv|]eqn:hc;try discriminate;inversion hm;subst name.
  unfold nestArity;rewrite(FormerLookupFacts.context_find _ _ _ _ _ context_run),(former_lookup m cv hc),
    (proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))),(hi m cv hc).
  unfold FormerCheckFacts.indices;rewrite length_skipn;reflexivity.
Qed.
Theorem constructor_levels:forall ctors sortss,
  checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sortss)->
  forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Proof.
  intros ctors sortss hr cv nf hc;pose proof(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ hr))as he.
  rewrite he in hc;apply in_concat in hc as[cs[hcs hc]];apply in_map_iff in hcs as[[ms former][hcs_eq hpair]];cbn[fst]in hcs_eq;subst cs.
  rewrite same_levels;apply(proj2(BlockShapeMetadata.shape _ _ _ shape_run)cv nf).
  unfold InductiveBlocks.allCtors;apply in_concat;exists(InductiveBlocks.ms_ctors ms);split;[apply in_map;rewrite <-same_members;exact(combine_left _ _ _ _ _ _ hpair)|exact hc].
Qed.
Theorem constructor_runs:forall ids,
  (forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv)->
  forall ctors sortss,checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sortss)->
  forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)(nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,nth m sortss[]).
Proof.
  intros ids hids ctors sortss hr m cs hc;destruct(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ hr)as[he hrows].
  rewrite he,nth_error_map in hc;destruct(nth_error(combine(InductiveBlocks.bs_members p)cvs)m)as[[ms cv]|]eqn:hm;try discriminate;
    inversion hc;subst cs;cbn[fst].
  destruct(combine_nth_inv _ _ _ _ _ _ _ hm)as[hms hcv].
  destruct(hrows m ms cv hm)as[sorts[hs hcheck]];rewrite(nth_error_nth _ _ []hs),(nth_error_nth _ _ InductiveBlocks.defaultCV hcv).
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hn[hlps[hnp rest]]].
  assert(hname:nth_error(ctxNames ctx)m=Some(cv_name(InductiveBlocks.ms_cvT ms))).
  { rewrite hn;unfold InductiveBlocks.memberNames;rewrite nth_error_map,hms;reflexivity. }
  rewrite(nth_error_nth _ _ NAnon hname),hlps,hnp.
  assert(hsort:ctxSort ctx=InductiveBlocks.bs_resSort p).
  { pose proof context_run as hx;unfold blockNestCtx in hx;apply bind_ok in hx as[c[hfirst hx]];
      apply bind_ok in hx as[[ps tail][hopen hx]];apply bind_ok in hx as[hs'[hholes hx]];inversion hx;reflexivity. }
  rewrite hsort,hids with(cv:=cv)by exact hcv;rewrite hnp.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[h1[hmem[hparams hitems]]].
  destruct(hitems m cv hcv)as[ms'[hms'[htele rest']]].
  rewrite hmem,hms' in hms;inversion hms;subst ms'.
  rewrite hparams,(proj1(proj2(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ htele))).
  rewrite <-hparams;exact hcheck.
Qed.
End Metadata.
End AcceptedBlockMetadata.
Print Assumptions AcceptedBlockMetadata.metadata.
Print Assumptions AcceptedBlockMetadata.constructor_levels.
