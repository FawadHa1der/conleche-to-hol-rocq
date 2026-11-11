(** The true source valuation is fully admissible once earlier-depth
    true elements satisfy G. Both member and frame clauses are derived
    from actual named-former fibres and computed finite ownership. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberLeaf SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeTop.
Import BlockPositivity NestedPositivity OpenTyping.
Section Top.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Variables(ops:BlockInstall.BlockInstallation.CheckerOps)(ns:list PosTree)(par:nat->nat)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis own_recorded:In own blocks.
Hypothesis names:StoredLfpDatum.names own=ctxNames ctx.
Hypothesis members:length(ctxNames ctx)=StoredLfpDatum.members own.
Hypothesis common:forall m cv caps,m<StoredLfpDatum.members own->
  Env_find env(StoredLfpDatum.member own m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Hypothesis param_count:length(ctxParams ctx)=ctxNumParams ctx.
Hypothesis bindings:SourceOpenBindings.Bound(ctxParams ctx).
Hypothesis count:ctxNumParams ctx<=length xs.
Hypothesis stored_count:length(StoredLfpDatum.params own phi)=ctxNumParams ctx.
Hypothesis own_fit:StoredLfpDatum.ParameterSat C M H own phi(SourceRootValuation.parameters ctx base xs).
Hypothesis parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Hypothesis runs:Forall(SourceNodeRuns.Runs ops env ctx)ns.
Hypothesis parents:SourceNodeOwners.ParentPtrs ns par.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis fits:forall t,In t ns->StoredLfpDatum.ParameterSat C M H
  (SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))
  (LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t)))
  (SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Hypothesis contexts:forall t,In t ns->SourceNodeContextMotive.Node cval env phi ctx root trueVal t.
Local Abbreviation datum:=(SourceNodeAdmissible.datum env own blocks ns).
Local Abbreviation psi:=(SourceNodeAdmissible.levels env ns phi).
Local Abbreviation frame:=(SourceNodeAdmissible.frame C M H cval env ctx ns phi base xs).
Local Abbreviation Adm:=(SourceNodeAdmissible.Adm C M H cval env ctx own blocks ns phi base xs root).
Theorem checked:forall b,b<S(length ns)->forall G,
  (forall b' m t y,b'<S(length ns)->SourcePosTree.depth ns b'<SourcePosTree.depth ns b->
    m<StoredLfpDatum.width(datum b')->P.mem C t(StoredLfpDatum.indices C M H(datum b')(psi b')(frame b')m)->
    P.mem C y(P.app C M(StoredLfpDatum.carrier C M H(datum b')(psi b')(frame b')m)t)->G b' m t y)->
  Adm par b G(frame b).
Proof.
  intros[|b]bound G previous;[reflexivity|].
  set(t:=nth b ns SourcePosTree.defaultTree).
  assert(listed:In t ns)by(apply nth_In;lia).
  pose proof(proj1(Forall_forall _ _)runs t listed)as run.
  destruct(contexts t listed)as[closed sat].
  exists(trueVal(SourcePosTree.ancestor t));split;fold t.
  - constructor.
    + exact sat.
    + intros i outside;reflexivity.
    + intros m member is size y element;split;[intro fit|intros _;exact element].
      apply(previous 0 m _ y);[lia|apply SourcePosTree.root_shallower;lia| | |].
      * pose proof(StoredLfpDatum.members_first C M H own cval(StoredContainerCoverage.clauses C M H cval presentations own own_recorded));cbn[SourceNodeAdmissible.datum SourceNodeList.datum];rewrite members in member;lia.
      * exact(SourceNodeAdmissible.point_member C M H cval env ctx own blocks ns phi base xs 0 m is fit).
      * unfold SourceNodeAdmissible.point;cbn[SourceNodeAdmissible.datum SourceNodeAdmissible.levels SourceNodeAdmissible.frame SourceNodeAdmissible.point SourceNodeList.datum SourceNodeList.levels].
        rewrite <-(SourceRootMemberLeaf.reading C M H env model ctx own
          (StoredContainerCoverage.clauses C M H cval presentations own own_recorded)(syntax own own_recorded)(levels own own_recorded)
          names members common param_count bindings phi base xs(SourcePosTree.ancestor t)m count stored_count own_fit member is fit).
        exact element.
    + intros i h found.
      assert(entry:SourceNodeOwners.entry ns(S b)=t)by(apply SourceNodeCoordinates.entry_successor).
      destruct(SourceNodeOwnerFacts.checked C M H TupleExt env model ctx own presentations cover syntax readings levels ops ns par phi base xs
        runs parents frames fits count parameters(S b)ltac:(lia)ltac:(lia)i h ltac:(rewrite entry;exact closed)ltac:(rewrite entry;exact found))
        as[pos[obound[depth[member[[extra[middle[equal size]]][key[component leaf]]]]]]].
      rewrite entry in equal,key,leaf.
      set(o:=SourceNodeOwners.owner ns par(S b)i)in *.
      split;[exact pos|split;[exact obound|split;[exact member|split]]].
      * exists middle;rewrite equal,length_app;cbn[length].
        replace(length extra+S(length(middle++SourcePosTree.ancestor(SourceNodeOwners.entry ns o)))-i)with(S(length extra))by lia.
        rewrite skipn_app;replace(S(length extra)-length extra)with 1 by lia.
        rewrite skipn_all2 by lia;reflexivity.
      * split.
        -- rewrite(SourceNodeFrameTie.lower_frame C M H TupleExt cval env ctx phi base xs _ count)in key.
           rewrite(SourceNodeAdmissible.frame_positive C M H cval env ctx ns phi base xs o pos);exact key.
        -- intros is size' y element;split;[intro fit|intros _;exact element].
           apply(previous o _ _ y);[lia|exact depth| | |].
           ++ pose proof(StoredLfpDatum.members_first C M H(datum o)cval
                (StoredContainerCoverage.clauses C M H cval presentations(datum o)
                  (SourceNodeList.datum_recorded V own blocks env ns o own_recorded)));unfold SourceNodeAdmissible.component,SourceNodeAdmissible.datum in *.
              exact(Nat.lt_le_trans _ _ _ component H0).
           ++ exact(SourceNodeAdmissible.point_member C M H cval env ctx own blocks ns phi base xs o _ is fit).
           ++ unfold SourceNodeAdmissible.point,SourceNodeAdmissible.indexFit,SourceNodeAdmissible.component,SourceNodeAdmissible.datum,SourceNodeAdmissible.levels in *.
              rewrite(SourceNodeAdmissible.frame_positive C M H cval env ctx ns phi base xs o pos)in fit|-*.
              unfold ST in *.
              rewrite <-(leaf is fit);exact element.
  - exact(SourceNodeAncestorFrame.reading C M H TupleExt cval env ctx phi base xs t count(proj1(proj2(proj2 run)))(frames t listed)).
Qed.
End Top.
End SourceNodeTop.
Print Assumptions SourceNodeTop.checked.
