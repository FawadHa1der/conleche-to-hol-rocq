(** New actual owner-group coordinates satisfy complete admission under addOwn, including off-index fallback. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare BlockPositivity
  OpenTyping HoleMono SpineModel TupleTower SourceFrame GeneratedPrefixClosed NestedSubstitutionReading
  StoredLfpDatum StoredFormerSyntax StoredFormerSignature StoredFormerLevels StoredConstructorReading StoredContainerCoverage StoredContainerGroup
  StoredGroupCoordinates StoredNamedHoleValue NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeList SourceNodeMetadata
  SourceCanonicalNodeGroup SourceNodeReadback SourceNodeValuation SourceNodeAncestorFrame SourceNodeOwners SourceNodeHoleReading SourceNodeCoordinates SourceNodeAdmissible SourceNodeIndexDomains SourceNodeStackPositions
  SourceNodeHoleIndexArity SourceNodeScopes StoredGroupValues StoredHoleAdmission NestedRec Tuple SourceNodeHoleValue.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeGroupAdmission.
Import BlockPositivity NestedPositivity OpenTyping.
Section Leaf.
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
Theorem checked:forall ops ns b phi base xs G sigma Y,
  let t:=SourceNodeOwners.entry ns b in
  let prog:=SourcePosTree.ancestor t in
  let news:=SourceNodeOwners.group ctx t in
  let d:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let rho:=SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog sigma(keyArgs(SourcePosTree.key t))in
  let actual:=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t in
  let vals:=StoredGroupValues.values C M H d psi(SourcePosTree.group t)rho Y in
  let bigger:=NestedRecursion.addOwn C M G b(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d psi actual)Y in
  0<b->SourceNodeRuns.Runs ops env ctx t->ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack prog->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))(keyArgs(SourcePosTree.key t))->
  StoredLfpDatum.ParameterSat C M H d psi actual->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hiAt ctx(length prog))(ctxNumParams ctx)(hiAt ctx(length prog)))sigma
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog)->
  Tuples.InTupleSpace C M(StoredLfpDatum.level d psi)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d psi rho)Y->
  forall i h,nth_error(rev(rev news++prog))i=Some h->length prog<=i->forall is,
  length is+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->
  SourceNodeAdmissible.FittedOrBelow C M H cval env ctx own blocks ns phi base xs bigger(rev news++prog)
    (HoleMonotonicity.consList vals sigma)(hiAt ctx(length(rev news++prog))-1-hiAt ctx i)b
    (SourceNodeAdmissible.component env own blocks ns b(keyName(holeKey h)))is.
Proof.
  intros ops ns b phi base xs G sigma Y t prog news d psi rho actual vals bigger positive run count params closed frames sat agree typed i h found lower is arity.
  destruct(SourceNodeStackPositions.group_position ctx t i h found lower)as[j[p[selected[index equal]]]].
  assert(belongs:In h news).
  { rewrite equal;unfold news,SourceNodeOwners.group,grpNews;apply in_map_iff;exists p;split;[reflexivity|exact(nth_error_In _ _ selected)]. }
  assert(grown_closed:SourceNodeReadback.ClosedStack(rev news++prog)).
  { apply SourceNodeScopes.group_stack;[exact closed|].
    apply Forall_forall;intros e inside;exact(proj1(proj2(proj1(Forall_forall _ _)frames e inside))). }
  destruct(SourceNodeHoleValue.reading C M H TupleExt env model ctx own presentations cover signatures syntax readings levels
    ops t phi base xs(rev news++prog)i h run count params grown_closed found lower ltac:(exists(rev news);reflexivity)belongs frames sat)
    as[member reading].
  fold d psi actual in member,reading.
  pose proof(SourceNodeHoleIndexArity.group C M H env ctx cval own presentations cover syntax readings ops t run h belongs psi)as size.
  fold d in size.
  assert(stored:In d blocks).
  { destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover ops t run)as[_[stored _]];exact stored. }
  assert(width:StoredGroupCoordinates.index d(keyName(holeKey h))<StoredLfpDatum.width d).
  { exact(Nat.lt_le_trans _ _ _ member(StoredLfpDatum.members_first C M H d cval(StoredContainerCoverage.clauses C M H cval presentations d stored))). }
  pose proof(SourceNodeIndexDomains.member C M H TupleExt env ctx cval own presentations cover syntax readings ops t phi base xs sigma
    run count frames agree _ member)as domains.
  fold d psi rho actual in domains.
  assert(value:HoleMonotonicity.consList vals sigma(hiAt ctx(length(rev news++prog))-1-hiAt ctx i)=
    StoredLfpDatum.holeValue C M H d psi rho Y(StoredGroupCoordinates.index d(keyName(holeKey h)))).
  { rewrite equal;cbn[holeKey keyName];unfold vals.
    replace(hiAt ctx(length(rev news++prog))-1-hiAt ctx i)with(length(SourcePosTree.group t)-1-j).
    - exact(StoredGroupValues.position C M H d psi(SourcePosTree.group t)rho Y sigma j p selected).
    - assert(j<length(SourcePosTree.group t))by(apply nth_error_Some;rewrite selected;discriminate).
      unfold news,SourceNodeOwners.group,grpNews,hiAt;rewrite length_app,length_rev,length_map,index;unfold prog;lia. }
  unfold SourceNodeAdmissible.FittedOrBelow,SourceNodeAdmissible.indexFit,SourceNodeAdmissible.point,SourceNodeAdmissible.component,
    SourceNodeAdmissible.datum,SourceNodeAdmissible.levels.
  rewrite(SourceNodeAdmissible.frame_positive C M H cval env ctx ns phi base xs b positive),
    (SourceNodeCoordinates.datum V own blocks env ns b positive),(SourceNodeCoordinates.levels env ns phi b positive).
  fold t d psi actual;intros y element;rewrite value in element.
  destruct(StoredHoleAdmission.checked C M H d psi rho actual Y b G _ is width typed domains ltac:(lia)y element)as[good off].
  split;[exact good|intro outside].
  pose proof(f_equal(fun f=>SpineModel.apps f is)reading)as applied.
  exact(eq_rect _ (P.mem C y)(off outside)_ (eq_sym applied)).
Qed.
End Leaf.
End SourceNodeGroupAdmission.
Print Assumptions SourceNodeGroupAdmission.checked.
