(** The canonical whole-application replacement law is derived from the
    actual installed former values at the true stored carrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping HoleMono NestedHoleRelation
  ReplacementReading FormerReplacementReading StoredLfpDatum StoredFormerSignature StoredFormerHole
  StoredFormerLevels StoredConstructorReading.
Import ListNotations.
Unset Implicit Arguments.
Module StoredConstructorImage.
Import BlockInstallation BlockPositivity OpenTyping.
Section Image.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Lemma parameters:forall psi base ps X np,length ps=np->
  WholeApplicationReading.placeholderValues(np+StoredLfpDatum.members datum)0 np
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)X)=ps.
Proof.
  intros psi base ps X np count;rewrite FormerReplacementReading.placeholderValues_seq.
  transitivity(map(fun i=>nth i ps(P.pt C M))(seq 0 np)).
  2:{ rewrite <-count;apply FormerReplacementReading.map_seq_nth. }
  apply map_ext_in.
  intros i inside;apply in_seq in inside.
  unfold StoredLfpDatum.frame;rewrite NestedHoleRelation.cons_after by(rewrite length_map,length_seq;lia).
  rewrite length_map,length_seq;replace(np+StoredLfpDatum.members datum-1-i-StoredLfpDatum.members datum)with(np-1-i)by lia.
  rewrite <-count;apply NestedHoleRelation.cons_low;apply nth_error_nth';lia.
Qed.
Lemma hole:forall psi rho X np m,m<StoredLfpDatum.members datum->
  interp cval env psi(StoredLfpDatum.frame C M H datum psi rho X)
    (readAt(np+StoredLfpDatum.members datum)(EFVar(np+m)(ESort LZero)))=
  StoredLfpDatum.holeValue C M H datum psi rho X m.
Proof.
  intros psi rho X np m bound;cbn[readAt closeN interp];unfold StoredLfpDatum.frame.
  replace(np+StoredLfpDatum.members datum-1-(np+m))with(StoredLfpDatum.members datum-1-m)by lia.
  assert(selected:nth_error(map(StoredLfpDatum.holeValue C M H datum psi rho X)(seq 0(StoredLfpDatum.members datum)))m=
    Some(StoredLfpDatum.holeValue C M H datum psi rho X m)).
  { rewrite nth_error_map,nth_error_seq.
    assert(test:(m<?StoredLfpDatum.members datum)=true)by(apply Nat.ltb_lt;exact bound);rewrite test;reflexivity. }
  pose proof(NestedHoleRelation.cons_low _ rho _ _ selected)as value;rewrite length_map,length_seq in value;exact value.
Qed.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall psi base ps,length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  WholeApplicationReading.ImageLaw cval env psi(nestCanonSub(StoredLfpDatum.names datum)(map LParam(cv_lparams cv))np)
    0 np(np+length(StoredLfpDatum.names datum))
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base))).
Proof.
  intros c j cv np nf entry psi base ps count sat n us h image;unfold nestCanonSub in image.
  destruct(InductiveBlocks.levelListEq us(map LParam(cv_lparams cv)))eqn:equal;try discriminate.
  apply FormerReplacementReading.levelListEq_sound in equal;subst us.
  destruct(InductiveBlocks.findNameIdx(StoredLfpDatum.names datum)n)as[m|]eqn:member;try discriminate.
  inversion image;subst h;apply InductiveBlocks.findNameIdx_sound in member.
  assert(bound:m<StoredLfpDatum.members datum)by(rewrite <-names;apply nth_error_Some;rewrite member;discriminate).
  assert(named:StoredLfpDatum.member datum m=n)by(unfold StoredLfpDatum.member;exact(nth_error_nth _ _ NAnon member)).
  destruct(StoredConstructorReading.common_levels C M H datum env c j cv np nf entry m bound)
    as[former[caps[found lparams]]].
  rewrite names,parameters by exact count.
  rewrite(hole psi _ _ np m bound).
  rewrite <-named;cbn[interp];rewrite found;cbn[toConstantVal].
  rewrite <-lparams,(StoredFormerLevels.named env cval datum levels m former caps bound found psi).
  apply(StoredFormerHole.applied C M H datum cval clause signature m psi base ps bound);[|exact sat].
  destruct(StoredConstructorReading.canonical C M H datum env c j cv np nf entry)
    as[crest[canon[free readings]]].
  rewrite(proj1(readings psi));exact count.
Qed.
End Image.
End StoredConstructorImage.
Print Assumptions StoredConstructorImage.checked.
