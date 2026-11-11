(** Actual root former applications inhabit their computed source hole
    annotations. The declaration model and fitted raw parameter telescope
    discharge membership, including proof-valued applications. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity OpenTyping
  HoleMono FlatPosMono SpineModel FittedApplication SourceSpines SourceFrame SourceConstants SourceLevelSupport
  SourceVariableBindings SourceOpenBindings HoleBindingSyntax FlatConstructorInstall MemberHoleAnnotations.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootHoleTyping.
Import BlockInstallation BlockPositivity OpenTyping.
Section Root.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat).
Local Abbreviation cval:=(em_cval model).
Theorem actual:forall vars n cv caps ty pds ids s base values,
  SourceOpenBindings.Bound vars->Env_find env n=Some(CIInd cv caps)->
  SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv)->
  InductiveBlocks.stripPis(length vars)(cv_type cv)=Some(pds,InductiveBlocks.mkPis ids(ESort s))->
  instPisWith vars(cv_type cv)=Some ty->length values=length vars->
  HoleMonotonicity.SpineFit cval env phi base pds values->
  SourceFrame.Frame(length vars)ty /\
  FlatPositivityMono.TypeAt cval env phi(HoleMonotonicity.consList values base)(length vars)ty /\
  interp cval env phi(HoleMonotonicity.consList values base)
    (readAt(length vars)(mkAppN(EConst n(map LParam(cv_lparams cv)))vars)) ∈ˢ
    interp cval env phi(HoleMonotonicity.consList values base)(readAt(length vars)ty).
Proof.
  intros vars n cv caps ty pds ids s base values bound found scoped strip instantiate size fit.
  destruct scoped as[declared[closed bounded]].
  destruct(@em_type_ok V ST env model n(CIInd cv caps)found phi base(map LParam(cv_lparams cv))
    ltac:(cbn[toConstantVal];rewrite length_map;reflexivity))as[rawTyped[rawSort rawMember]].
  cbn[toConstantVal]in rawTyped,rawSort,rawMember.
  rewrite SourceLevelSupport.identity in rawTyped,rawSort,rawMember by exact declared.
  assert(free:fvarRange(cv_type cv)=0)by(apply FlatConstructorInstallation.hasFvar_range;exact closed).
  destruct(MemberHoleAnnotations.annotation cval env phi vars(cv_type cv)ty pds ids s bound free bounded strip instantiate
    base values size rawTyped rawSort fit)as[typed same].
  split.
  - apply(proj1(HoleBindingSyntax.specialize vars(cv_type cv)ty vars
      ltac:(intros a inside;split;[apply HoleBindingSyntax.frame_member|apply SourceOpenBindings.self];assumption)
      (SourceConstants.closed_frame _ _ closed bounded)(HoleBindingSyntax.known_closed _ _ closed)instantiate)).
  - split;[exact typed|rewrite same,SourceSpines.reading,SpineModel.interp_apps].
    change(readAt(length vars)(EConst n(map LParam(cv_lparams cv))))with(EConst n(map LParam(cv_lparams cv))).
    rewrite map_map,(MemberHoleAnnotations.parameter_values cval env phi vars bound values base size).
    destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[count rebuilt].
    apply(FittedApplication.member cval env phi pds values base _ _ fit);rewrite rebuilt;assumption.
Qed.
End Root.
End SourceRootHoleTyping.
Print Assumptions SourceRootHoleTyping.actual.
