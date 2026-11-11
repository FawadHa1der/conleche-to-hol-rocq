(** Full admission for the walk valuation at an actual child stack.
    Old owner clauses are transported and new group clauses are derived
    from actual N2, stored holes and the caller candidate tuple. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberHole SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible SourceNodeHoleValue SourceNodeStackSuffix SourceNodeHoleIndexArity SourceHoleFrameCases FlatPosMono NestedMonoMotive SourceStackBindings StoredFormerSignature HoleSpineLanding StoredHoleLanding Tuple StoredGroupCoordinates SourceNodeStackTransport SourceNodeStackPositions SourceNodeInheritedFrames
  SourceNodeGroupAdmission SourceNodeOwnerFrame SourceNodeChildOwner StoredGroupValues NestedRec SourceVariableBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeChildAdmission.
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
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Variables(ops:BlockInstall.BlockInstallation.CheckerOps)(ns:list PosTree)(par:nat->nat)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis count:ctxNumParams ctx<=length xs.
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
Local Abbreviation Val:=(SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root).
Theorem checked:forall b G sigma Y owner',
  let t:=SourceNodeOwners.entry ns b in
  let prog:=SourcePosTree.ancestor t in
  let news:=SourceNodeOwners.group ctx t in
  let d:=datum b in
  let u:=psi b in
  let actual:=frame b in
  let rho:=SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog sigma(keyArgs(SourcePosTree.key t))in
  let vals:=StoredGroupValues.values C M H d u(SourcePosTree.group t)rho Y in
  let bigger:=NestedRecursion.addOwn C M G b(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u actual)Y in
  0<b->b<=length ns->Val(SourceNodeOwners.owner ns par b)G prog sigma->
  Tuples.InTupleSpace C M(StoredLfpDatum.level d u)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u rho)Y->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root(rev news++prog)))(HoleMonotonicity.consList vals sigma)->
  (forall i,owner' i=if i<?length prog then SourceNodeOwners.owner ns par b i else b)->
  Val owner' bigger(rev news++prog)(HoleMonotonicity.consList vals sigma).
Proof.
  intros b G sigma Y owner' t prog news d u actual rho vals bigger positive bound accepted typed satisfied owners.
  assert(listed:In t ns)by(apply SourceNodeOwners.entry_in;assumption).
  pose proof(proj1(Forall_forall _ _)runs t listed)as run.
  pose proof(frames t listed)as keyframes.
  pose proof(proj1(contexts t listed))as closed.
  assert(valsize:length vals=length(rev news)).
  { unfold vals;rewrite StoredGroupValues.length_values,length_rev;unfold news,SourceNodeOwners.group,grpNews;rewrite length_map;reflexivity. }
  assert(datum_eq:d=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))).
  { apply SourceNodeCoordinates.datum;exact positive. }
  assert(level_eq:u=LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))).
  { apply SourceNodeCoordinates.levels;exact positive. }
  assert(frame_eq:actual=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
  { apply SourceNodeAdmissible.frame_positive;exact positive. }
  destruct accepted as[old_sat agreement members nested].
  assert(old:Val(SourceNodeOwners.owner ns par b)G prog sigma)by(constructor;assumption).
  constructor;[exact satisfied| | |].
  - exact(SourceNodeStackTransport.agree C M H cval env ctx phi base xs(rev news)prog vals sigma valsize agreement).
  - intros m member is size;apply(SourceNodeStackTransport.fitted C M H cval env ctx phi base xs own blocks ns
      (rev news)prog vals sigma G bigger(ctxNumParams ctx+m)0 m is valsize ltac:(unfold hiAt;lia)
      ltac:(intros;left;assumption));exact(members m member is size).
  - intros i h found;pose proof(found)as whole;rewrite rev_app_distr,rev_involutive in found.
    rewrite owners;destruct(i<?length prog)eqn:old_index.
    + apply Nat.ltb_lt in old_index;rewrite nth_error_app1 in found by(rewrite length_rev;exact old_index).
      destruct(nested i h found)as[pos[limit[member[suffix[key values]]]]].
      split;[exact pos|split;[exact limit|split;[exact member|split]]].
      * rewrite SourceNodeStackPositions.inherited_suffix by lia;exact suffix.
      * split.
        -- rewrite(SourceNodeStackTransport.key_frame C M H cval env ctx phi base xs(rev news)prog(keyArgs(holeKey h))
             (SourceNodeInheritedFrames.checked C M H cval env ctx own blocks ns phi base xs root frames _ _ _ _ old i h found));exact key.
        -- intros is size;apply(SourceNodeStackTransport.fitted C M H cval env ctx phi base xs own blocks ns
             (rev news)prog vals sigma G bigger(hiAt ctx i)_ _ is valsize ltac:(unfold hiAt;lia)
             ltac:(intros;left;assumption));exact(values is size).
    + apply Nat.ltb_ge in old_index;rewrite nth_error_app2,length_rev in found by(rewrite length_rev;exact old_index).
      assert(member:In h news)by(exact(nth_error_In _ _ found)).
      split;[exact positive|split;[exact bound|split;[exact member|split]]].
      * exact(SourceNodeStackPositions.new_suffix NestHole(rev news)prog i old_index).
      * split.
        -- pose proof(SourceNodeOwnerFrame.reading C M H TupleExt cval env ctx phi base xs ops t(rev news++prog)h run count
             ltac:(exists(rev news);reflexivity)member keyframes)as key.
           rewrite(SourceNodeFrameTie.lower_frame C M H TupleExt cval env ctx phi base xs _ count)in key.
           change(SourceNodeAdmissible.keyFrame C M H cval env ctx phi base(rev news++prog)(trueVal(rev news++prog))(keyArgs(holeKey h))=actual).
           rewrite frame_eq;exact key.
        -- intros is size;unfold bigger,vals;rewrite datum_eq,level_eq in typed;rewrite datum_eq,level_eq,frame_eq.
           exact(SourceNodeGroupAdmission.checked C M H TupleExt env model ctx own presentations cover signatures syntax readings levels
             ops ns b phi base xs G sigma Y positive run count parameters closed keyframes(fits t listed)agreement typed i h whole old_index is size).
Qed.
Theorem child:forall b child G sigma Y,
  let t:=SourceNodeOwners.entry ns b in
  let prog:=SourcePosTree.ancestor t in
  let news:=SourceNodeOwners.group ctx t in
  let d:=datum b in
  let u:=psi b in
  let actual:=frame b in
  let rho:=SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog sigma(keyArgs(SourcePosTree.key t))in
  let vals:=StoredGroupValues.values C M H d u(SourcePosTree.group t)rho Y in
  let bigger:=NestedRecursion.addOwn C M G b(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u actual)Y in
  0<b->b<=length ns->par child=b->b<child->Val(SourceNodeOwners.owner ns par b)G prog sigma->
  Tuples.InTupleSpace C M(StoredLfpDatum.level d u)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u rho)Y->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root(rev news++prog)))(HoleMonotonicity.consList vals sigma)->
  Val(SourceNodeOwners.owner ns par child)bigger(rev news++prog)(HoleMonotonicity.consList vals sigma).
Proof.
  intros b child G sigma Y t prog news d u actual rho vals bigger positive bound parent earlier accepted typed satisfied.
  exact(checked b G sigma Y(SourceNodeOwners.owner ns par child)positive bound accepted typed satisfied
    (fun i=>SourceNodeChildOwner.owner ns par b child parent earlier i)).
Qed.
End Top.
End SourceNodeChildAdmission.
Print Assumptions SourceNodeChildAdmission.checked.
Print Assumptions SourceNodeChildAdmission.child.
