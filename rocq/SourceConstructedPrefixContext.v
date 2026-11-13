(** Fitting the actual generated prefix gives the initial current-model
    context. The first stored former, its opening and every stored law
    come from the same accepted constructor-stage witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts NestedStoredDatum NestedStoredPresentation NestedStoredMetadata
  SourceSignedFoundation SourceConstructorContext NestedContextReindex SourceContextValuation
  SourceConstructedRootAdmission InstalledMinorConstructor FormerLookupFacts
  StoredLfpDatum SourcePrefixRootContext SourceNodeContextMotive SourceNodeValuation SourceOpenBindings
  HoleMono FlatTeleAcc SourceRecursorWitness.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedPrefixContext.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Definition presentation:=NestedStoredPresentation.constructed C M H env old mode fuel sourceNp decl raw q out result
  shape prior verified TupleExt OccChoice TreeMeta.
Theorem fitted:forall phi g pre base xs,
  prefixBinders g=Some pre->genParams g=ctxParams ctx->genNumParams g=ctxNumParams ctx->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  ctxNumParams ctx<=length xs /\SourceOpenBindings.Bound(ctxParams ctx++holes) /\
  SourceNodeContextMotive.Ready(em_cval middle)envC phi ctx(ctxParams ctx++holes)
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs)[].
Proof.
  intros phi g pre base xs prefix params number fit.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as contextRun.
  destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ contextRun)as[cv[tail[member opened]]].
  assert(bound:0<StoredLfpDatum.members own).
  { change(0<length(ctxNames ctx)).
    rewrite <-(NestedStoredMetadata.names C M H env old mode fuel decl raw q out result),length_map.
    apply nth_error_Some;rewrite member;discriminate. }
  pose proof(NestedStoredMetadata.member_lookup C M H env old mode fuel decl raw q out result 0 bound)as found.
  rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member)in found.
  assert(holeRun:nestHoles next=Some holes).
  { rewrite <-(NestedContextReindex.holes ctx(Env_find envC)
      (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result)));
    exact(proj2(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun))))). }
  pose proof(SourcePrefixRootContext.fitted C M H envC middle phi next own holes
    (NestedStoredPresentation.clause C M H _ _ _ presentation)
    (NestedStoredPresentation.signature C M H _ _ _ presentation)
    (NestedStoredPresentation.syntax C M H _ _ _ presentation)eq_refl eq_refl
    (SourceConstructedRootAdmission.common C M H env old mode fuel sourceNp decl raw q out result shape)
    (fun _=>eq_refl)(NestedStoredDatum.parameters C M H env old mode fuel decl raw q out result phi)holeRun
    g pre 0 cv(InductiveBlocks.blockCapsAt(passShape q)0(InductiveBlocks.blockRawRec raw))tail base xs prefix
    (eq_sym params)(eq_sym number)bound found ltac:(rewrite number,params;exact opened)fit)as ready.
  change(ctxNumParams ctx<=length xs /\SourceOpenBindings.Bound(ctxParams ctx++holes) /\
    SourceNodeContextMotive.Ready(em_cval middle)envC phi next(ctxParams ctx++holes)
      (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi next base xs)[])in ready.
  destruct ready as[count[bindings[closed sat]]];split;[exact count|split;[exact bindings|split;[exact closed|]]].
  rewrite(SourceContextValuation.true_value C M H(em_cval middle)envC ctx(Env_find envC)phi base xs)in *.
  exact sat.
Qed.
Theorem returned:forall phi nested table rd initial cvs block recs g pre gens base xs,
  SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(ctxParams ctx)table rd initial cvs block recs g pre gens->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  ctxNumParams ctx<=length xs /\SourceOpenBindings.Bound(ctxParams ctx++holes) /\
  SourceNodeContextMotive.Ready(em_cval middle)envC phi ctx(ctxParams ctx++holes)
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs)[].
Proof.
  intros phi nested table rd initial cvs block recs g pre gens base xs facts fit.
  apply(fitted phi g pre base xs).
  - exact(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
  - exact(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
  - rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    symmetry;exact(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _
      (NestedPassFacts.context _ _ _ _ _ _ _ source))))).
  - exact fit.
Qed.
End Constructed.
End SourceConstructedPrefixContext.
Print Assumptions SourceConstructedPrefixContext.returned.
