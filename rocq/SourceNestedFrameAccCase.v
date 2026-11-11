(** The actual frame rule assembles accessibility, not a caller-supplied
    family law. Constructor iteration supplies recursive telescope proofs;
    N2/N3 and the stored syntax fix the parameter and payload universes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockInstall BlockPositivity SourceClaims CoreReduction CoreKnot NestedPosDeriv HoleAcc
  NestedMonoMotive NestedAccRows NestedFrameAccessibility StoredFrameLevels SourceNestedFrameSupports
  StoredContainerGroup StoredNestedUniverse StoredLfpDatum LevelCompare NestedFiniteConstructorSupports.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedFrameAccCase.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot.
Section Case.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx)(w:nat).
Local Abbreviation ops:=(opsAt mode fuel).
Hypothesis context_level:Level_eval phi(ctxSort ctx)=w.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem frame:forall prog us ds grp cs trees,
  (exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries))->
  NestedPositivity.groupCtors ctx(length ds)(map fst grp)=Some cs->
  (exists out,opInfer ops env(hiAt ctx(length prog))(mkAppN(EConst(fst(hd(NAnon,ESort LZero)grp))us)ds)=ret out)->
  let next:=rev(NestedPositivity.grpNews us ds(hiAt ctx(length prog))grp)++prog in
  NestedPositivity.PosD ops env ctx(NestedPositivity.ctors next(hiAt ctx(length prog)+length grp)us ds(map fst grp)
    (NestedPositivity.grpHoles(hiAt ctx(length prog))grp)cs)trees->
  NestedAccRows.Rows C M H env model phi ops ctx w next(hiAt ctx(length prog)+length grp)us ds(map fst grp)
    (NestedPositivity.grpHoles(hiAt ctx(length prog))grp)cs->
  NestedFrameAccessibility.Frame C M H env model phi ctx w prog us ds grp.
Proof.
  intros prog us ds grp cs trees container collected head_run next deriv rows
    datum clause signature syntax readings metadata group vars depth bound frames known.
  destruct(StoredFrameLevels.checked C M H env ctx(em_cval model)datum syntax readings metadata lookup
    ops(hiAt ctx(length prog))us ds grp cs next(hiAt ctx(length prog)+length grp)
    (NestedPositivity.grpHoles(hiAt ctx(length prog))grp)trees group container collected deriv)
    as[lps[unique[arity[counts[common levels]]]]].
  assert(payload:StoredLfpDatum.level datum(UniverseCompare.substFn phi lps us)=w).
  { assert(inside:In(hd(NAnon,ESort LZero)grp)grp).
    { destruct grp;[exfalso;exact(StoredContainerGroup.nonempty _ _ _ _ _ _ group eq_refl)|left;reflexivity]. }
    destruct(StoredContainerGroup.members _ _ _ _ _ _ group _ inside)as[m[member name]].
    destruct(common m member)as[cv[caps[found lparams]]].
    destruct(StoredContainerGroup.instantiated _ _ _ _ _ _ group _ inside)as[ni instantiated].
    rewrite name in instantiated.
    pose proof(StoredNestedUniverse.member C M H env ctx(em_cval model)datum clause syntax lookup
      m member cv caps us ds(hiAt ctx(length prog))ni(snd(hd(NAnon,ESort LZero)grp))found instantiated phi
      ltac:(symmetry;apply counts))as equal.
    rewrite lparams in equal;exact(eq_trans equal context_level). }
  exists lps;split;[exact unique|split;[exact arity|split;[exact counts|split;[exact common|split;[exact payload|]]]]].
  intros r inherited satisfied free symmetric left.
  pose proof(SourceNestedFrameSupports.accessible C M H env model phi mode fuel ctx datum
    clause signature syntax readings metadata lookup infer_calls defeq_calls eager_calls sort normal
    vars prog us ds grp cs lps depth ltac:(rewrite depth;exact group)container collected unique arity counts common levels
    bound frames known ltac:(rewrite depth;exact head_run)
    ltac:(rewrite payload,depth;exact rows)TupleExt TreeMeta OccChoice r inherited satisfied
    ltac:(rewrite payload;exact free)symmetric left)as result.
  unfold NestedFiniteConstructorSupports.Same in result;rewrite <-depth in result.
  unfold NestedFrameAccessibility.Out;rewrite <-payload,<-depth;exact result.
Qed.
End Case.
End SourceNestedFrameAccCase.
Print Assumptions SourceNestedFrameAccCase.frame.
