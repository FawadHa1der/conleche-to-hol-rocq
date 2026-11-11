(** A recorded former's canonical placeholder specialization is a real
    type for every candidate hole. Its raw telescope is read from the
    stored signature/syntax companions, and the parameter fit is recovered
    from satisfaction. Previous holes are crossed using source depth
    lifting, with no arbitrary free-variable interpretation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping SourceFrame SourceConstants SourceVariableBindings SourceOpenBindings
  HoleBindingSyntax HoleMono HoleFrame Tuple InductiveValues MemberHoleAnnotations SourceHoleSatisfaction
  FittedSpine FlatConstructorInstall FlatPosMono StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerLeaf.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCanonicalHole.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma placeholders:forall n,SourceOpenBindings.Bound(nestPhs n).
Proof.
  intros n i x found;unfold nestPhs in found;rewrite nth_error_map,nth_error_seq in found.
  destruct(i<?n)eqn:bound;[|discriminate];inversion found;subst x.
  exists(ESort LZero);split;[reflexivity|split].
  - unfold SourceFrame.Frame;repeat split;try reflexivity;intros l member;contradiction.
  - intros j ty member;contradiction.
Qed.
Section Types.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma sort_tail:forall fs rho tail s,
  WellDenoted cval env phi rho(InductiveBlocks.mkPis fs tail)->
  WellDenoted cval env phi rho(InductiveBlocks.mkPis fs(ESort s)) /\
    IsTy(interp cval env phi rho(InductiveBlocks.mkPis fs(ESort s))).
Proof.
  induction fs as[|f fs IH];intros rho tail s typed.
  - split;[exact I|apply IsTy_typeU].
  - cbn[InductiveBlocks.mkPis WellDenoted]in typed|-*;destruct typed as[wd[ty[rest types]]].
    split;[repeat split;try assumption|apply IsTy_piV].
    + intros x member;exact(proj1(IH(push x rho)tail s(rest x member))).
    + intros x member;exact(proj2(IH(push x rho)tail s(rest x member))).
Qed.
End Types.
Section Canonical.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Local Abbreviation frozen:=(StoredLfpDatum.frozenEnv datum).
Local Abbreviation values:=(StoredLfpDatum.frozenValues datum).
Theorem specialized:forall m cv caps np ty,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  instPisWith(nestPhs np)(cv_type cv)=Some ty->forall psi base ps X,
  length(StoredLfpDatum.params datum psi)=np->length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps base))X->
  SourceFrame.Frame np ty /\
  FlatPositivityMono.TypeAt values frozen psi(HoleMonotonicity.consList ps base)np ty /\
  P.mem C(StoredLfpDatum.holeValue C M H datum psi(HoleMonotonicity.consList ps base)X m)
    (interp values frozen psi(HoleMonotonicity.consList ps base)(readAt np ty)).
Proof.
  intros m cv caps np ty bound found run psi base ps X count size satisfied candidate.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[lookup[bounded[closed[declared[supported shape]]]]]]].
  rewrite found in lookup;inversion lookup;subst other info.
  destruct(shape psi)as[s[type level]].
  destruct(signature m bound psi base)as[tail[typed value_typed]].
  pose proof(sort_tail values frozen psi _ base tail s typed)as[raw_type raw_sort].
  rewrite <-type in raw_type,raw_sort.
  assert(own:length(StoredLfpDatum.ownParams datum m psi)=np).
  { rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound);exact count. }
  assert(fit:HoleMonotonicity.SpineFit values frozen psi base(StoredLfpDatum.ownParams datum m psi)ps).
  { apply FittedSpine.fixed;[lia|exact(StoredLfpDatum.parameter_sat C M H datum cval clause m bound psi _ satisfied)]. }
  assert(vars:length(nestPhs np)=np)by(unfold nestPhs;rewrite length_map,length_seq;reflexivity).
  assert(strip:InductiveBlocks.stripPis(length(nestPhs np))(cv_type cv)=
    Some(StoredLfpDatum.ownParams datum m psi,InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)(ESort s))).
  { rewrite vars,<-own,type,StoredContainerLeaf.mkPis_append;apply StoredContainerLeaf.strip_prefix. }
  assert(no_bvars:bvarBound(cv_type cv)=0)by(pose proof(proj1(SourceFrame.bounded_spec _ 0)bounded);lia).
  assert(framed:SourceFrame.Frame(length(nestPhs np))ty).
  { apply(proj1(HoleBindingSyntax.specialize(nestPhs np)(cv_type cv)ty(nestPhs np)
      ltac:(intros a member;split;[apply HoleBindingSyntax.frame_member|apply SourceOpenBindings.self];[apply placeholders|exact member|apply placeholders|exact member])
      (SourceConstants.closed_frame _ _ closed no_bvars)(HoleBindingSyntax.known_closed _ _ closed)run)). }
  destruct(MemberHoleAnnotations.candidate C M H values frozen psi(nestPhs np)(cv_type cv)ty
    (StoredLfpDatum.ownParams datum m psi)(StoredLfpDatum.indexFields datum m psi)s(placeholders np)
    (FlatConstructorInstallation.hasFvar_range _ closed)no_bvars strip run base ps ltac:(lia)raw_type raw_sort fit
    (StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(fun m=>StoredLfpDatum.indexLevel datum m psi)
    (fun m=>StoredLfpDatum.indexFields datum m psi)X m level
    ltac:(pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia)eq_refl candidate)as[annotation hole].
  rewrite vars in framed,annotation,hole;exact(conj framed(conj annotation hole)).
Qed.
Theorem selected:forall np types,
  StoredConstructorReading.HoleTypes datum env np types->forall m,m<StoredLfpDatum.members datum->forall psi base ps X prefix,
  length(StoredLfpDatum.params datum psi)=np->length ps=np->length prefix=m->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps base))X->
  WellDenoted values frozen psi(HoleMonotonicity.consList prefix(HoleMonotonicity.consList ps base))(nth m types(ESort LZero)) /\
  IsTy(interp values frozen psi(HoleMonotonicity.consList prefix(HoleMonotonicity.consList ps base))(nth m types(ESort LZero))) /\
  P.mem C(StoredLfpDatum.holeValue C M H datum psi(HoleMonotonicity.consList ps base)X m)
    (interp values frozen psi(HoleMonotonicity.consList prefix(HoleMonotonicity.consList ps base))(nth m types(ESort LZero))).
Proof.
  intros np types[len holes]m bound psi base ps X prefix count size plen sat candidate.
  destruct(holes m bound)as[cv[caps[ty[lookup[run type]]]]].
  destruct(specialized m cv caps np ty bound lookup run psi base ps X count size sat candidate)as[frame[typed member]].
  rewrite <-type,<-plen.
  pose proof(SourceHoleSatisfaction.lift_type values frozen psi np ty frame prefix _ typed)as[wd tyok].
  split;[exact wd|split;[exact tyok|]].
  rewrite(SourceHoleSatisfaction.lift_read values frozen psi np ty frame prefix _),plen;exact member.
Qed.
End Canonical.
End StoredCanonicalHole.
Print Assumptions StoredCanonicalHole.specialized.
Print Assumptions StoredCanonicalHole.selected.
