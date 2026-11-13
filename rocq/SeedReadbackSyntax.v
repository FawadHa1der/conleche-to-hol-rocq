(** The actual class seed abstraction and empty-stack read-back are
    inverse up to free-variable annotations. This is a syntactic law;
    neither semantic equality nor checker completeness is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockHoleFacts ReplacementReading ReplacementSpines NestedCanonicalLevels
  SourceNodeReadback CallSubstitutionSyntax CallErasedSyntax CallHoleReadback.
Import ListNotations.
Unset Implicit Arguments.
Module SeedReadbackSyntax.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Lemma ph_erased:forall n e b c us,phApp b e n=Some(c,us)->
  eraseFVarTys e=mkAppN(EConst c us)(map(fun i=>EFVar i(ESort LZero))(seq b n)).
Proof.
  induction n;intros e b c us checked;destruct e;cbn[phApp]in checked;try discriminate.
  - inversion checked;reflexivity.
  - destruct e2;discriminate.
  - destruct e2;try discriminate;destruct(n0=?b+n)eqn:index;try discriminate.
    apply Nat.eqb_eq in index;subst n0.
    rewrite seq_S,map_app,ReplacementSpines.mkAppN_append;cbn[map mkAppN].
    change(EApp(eraseFVarTys e1)(EFVar(b+n)(ESort LZero))=
      EApp(mkAppN(EConst c us)(map(fun i=>EFVar i(ESort LZero))(seq b n)))(EFVar(b+n)(ESort LZero))).
    rewrite(IHn e1 b c us checked);reflexivity.
Qed.
Lemma parameter_images:forall xs start,
  (forall i x,nth_error xs i=Some x->exists ty,x=EFVar(start+i)ty)->
  map eraseFVarTys xs=map(fun i=>EFVar i(ESort LZero))(seq start(length xs)).
Proof.
  induction xs as[|x xs IH];intros start bound;[reflexivity|].
  destruct(bound 0 x eq_refl)as[ty equal];rewrite Nat.add_0_r in equal;subst x.
  cbn[map eraseFVarTys replaceFVars length seq];f_equal;apply IH.
  intros i a found;destruct(bound(S i)a found)as[t same];exists t;replace(S start+i)with(start+S i)by lia;exact same.
Qed.
Theorem roundtrip:forall np f g h,
  (forall e r,appHole f 0 np e=Some r->ErasedEq e(replaceFVars h(replaceFVars g r)))->
  (forall i,i<np->exists ty,g i=Some(EFVar i ty))->
  (forall i,i<np->h i=None)->forall x,fvarRange x<=np->
  ErasedEq x(replaceFVars h(replaceFVars g(replaceApps f 0 np x))).
Proof.
  intros np f g h hit variable bottom x;induction x;intro scope;cbn[fvarRange]in scope;
    cbn[replaceApps];try reflexivity.
  - destruct(variable n ltac:(lia))as[ty image];cbn[replaceFVars];rewrite image;cbn[replaceFVars];rewrite bottom by lia;reflexivity.
  - destruct(appHole f 0 np(EConst n l))as[r|]eqn:found;[exact(hit _ _ found)|reflexivity].
  - destruct(appHole f 0 np(EApp x1 x2))as[r|]eqn:found;[exact(hit _ _ found)|].
    unfold ErasedEq,eraseFVarTys in *;cbn[replaceFVars];rewrite IHx1,IHx2 by lia;reflexivity.
  - unfold ErasedEq,eraseFVarTys in *;cbn[replaceFVars];rewrite IHx1,IHx2 by lia;reflexivity.
  - unfold ErasedEq,eraseFVarTys in *;cbn[replaceFVars];rewrite IHx1,IHx2 by lia;reflexivity.
  - unfold ErasedEq,eraseFVarTys in *;cbn[replaceFVars];rewrite IHx1,IHx2,IHx3 by lia;reflexivity.
  - unfold ErasedEq,eraseFVarTys in *;cbn[replaceFVars];rewrite IHx by exact scope;reflexivity.
Qed.
Theorem argument:forall ctx holes,nestHoles ctx=Some holes->
  length(ctxParams ctx)=ctxNumParams ctx->
  (forall i,i<ctxNumParams ctx->exists ty,nth_error(ctxParams ctx)i=Some(EFVar i ty))->
  forall x,fvarRange x<=ctxNumParams ctx->
  ErasedEq x(SourceNodeReadback.readback ctx[]
    (replaceFVars(nestKeyMap(ctxParams ctx)holes)
      (replaceApps(nestCanonSub(ctxNames ctx)(map LParam(ctxLps ctx))(ctxNumParams ctx))0(ctxNumParams ctx)x))).
Proof.
  intros ctx holes holesRun count parameters x range;unfold SourceNodeReadback.readback.
  apply roundtrip;[| | |exact range].
  - intros e r found;destruct(WholeApplicationReading.appHole_origin _ _ _ _ _ found)as[c[us[spine image]]].
    unfold nestCanonSub in image;destruct(InductiveBlocks.levelListEq us(map LParam(ctxLps ctx)))eqn:levels;try discriminate.
    apply NestedCanonicalLevels.levels_sound in levels;subst us.
    destruct(InductiveBlocks.findNameIdx(ctxNames ctx)c)as[j|]eqn:selected;try discriminate.
    inversion image;subst r;apply InductiveBlocks.findNameIdx_sound in selected.
    assert(jbound:j<length(ctxNames ctx))by(apply nth_error_Some;rewrite selected;discriminate).
    destruct(proj2(BlockHoleFacts.nestHoles_vars ctx holes holesRun)j jbound)as[ty hole].
    cbn[replaceFVars];unfold nestKeyMap;rewrite count.
    assert((ctxNumParams ctx+j<?ctxNumParams ctx)=false)as outside by(apply Nat.ltb_ge;lia).
    rewrite outside;replace(ctxNumParams ctx+j-ctxNumParams ctx)with j by lia;rewrite hole;cbn[replaceFVars].
    rewrite(CallHoleReadback.member ctx[](ctxNumParams ctx+j)ltac:(lia)ltac:(unfold hiAt;lia)).
    replace(ctxNumParams ctx+j-ctxNumParams ctx)with j by lia;rewrite(nth_error_nth _ _ NAnon selected).
    unfold ErasedEq;rewrite(ph_erased _ _ _ _ _ spine),CallErasedSyntax.apps.
    cbn[eraseFVarTys replaceFVars];f_equal.
    symmetry;rewrite <-count;apply parameter_images.
    intros i a item;assert(i<ctxNumParams ctx)by(rewrite <-count;apply nth_error_Some;rewrite item;discriminate).
    destruct(parameters i H)as[t other];rewrite item in other;inversion other;exists t;reflexivity.
  - intros i low;destruct(parameters i low)as[ty image];exists ty;unfold nestKeyMap;rewrite count.
    assert((i<?ctxNumParams ctx)=true)by(apply Nat.ltb_lt;exact low);rewrite H;exact image.
  - intros i low;exact(hole_below_parameters ctx i low[]).
Qed.
Theorem seed:forall ctx holes,nestHoles ctx=Some holes->
  length(ctxParams ctx)=ctxNumParams ctx->
  (forall i,i<ctxNumParams ctx->exists ty,nth_error(ctxParams ctx)i=Some(EFVar i ty))->
  forall name us args np,Forall(fun x=>fvarRange x<=ctxNumParams ctx)args->
  Forall2 ErasedEq args(map(SourceNodeReadback.readback ctx[])(keyArgs(fst(nestSeedOf ctx holes name us args np)))).
Proof.
  intros ctx holes holesRun count parameters name us args np scoped;
    cbn[nestSeedOf fst keyArgs];rewrite map_map;induction scoped;[constructor|constructor;[apply argument;assumption|exact IHscoped]].
Qed.
End SeedReadbackSyntax.
Print Assumptions SeedReadbackSyntax.seed.
