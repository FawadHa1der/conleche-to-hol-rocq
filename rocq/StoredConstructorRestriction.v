(** Restricting to an installed constructor's declared universes keeps
    its parameter frame satisfied and its payload universe unchanged.
    Both follow from the actual raw former telescope and stored companion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockHoleFacts HoleMono StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading
  StoredParameterFit StoredContainerLeaf StoredSyntaxDomains StoredDeclaredRestriction FittedSpine.
Import ListNotations.
Unset Implicit Arguments.
Module StoredConstructorRestriction.
Import BlockInstallation BlockPositivity.
Section Restriction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Variables(c j:nat)(cv:ConstantVal)(np nf:nat).
Hypothesis entry:StoredConstructorReading.Entry C M H datum env c j cv np nf.
Hypothesis member:c<StoredLfpDatum.members datum.
Lemma count:forall psi,length(StoredLfpDatum.params datum psi)=np.
Proof.
  intro psi;destruct(StoredConstructorReading.canonical C M H datum env c j cv np nf entry)as[crest[run[free reading]]];exact(proj1(reading psi)).
Qed.
Lemma own_parameters:forall psi theta,StoredLfpDatum.ownParams datum c psi=StoredLfpDatum.ownParams datum c theta.
Proof.
  intros psi theta;destruct(StoredFormerSyntax.telescope env cval datum syntax c member)
    as[former[caps[found[bounded[closed[declared[supported shapes]]]]]]].
  destruct(shapes psi)as[s[shape level]];destruct(shapes theta)as[s'[shape' level']].
  assert(first:InductiveBlocks.stripPis np(cv_type former)=Some(StoredLfpDatum.ownParams datum c psi,
    InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum c psi)(ESort s))).
  { rewrite shape,StoredContainerLeaf.mkPis_append,<-count with(psi:=psi),
      <-(StoredLfpDatum.parameter_length C M H datum cval clause c member psi);apply StoredContainerLeaf.strip_prefix. }
  assert(second:InductiveBlocks.stripPis np(cv_type former)=Some(StoredLfpDatum.ownParams datum c theta,
    InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum c theta)(ESort s'))).
  { rewrite shape',StoredContainerLeaf.mkPis_append,<-count with(psi:=theta),
      <-(StoredLfpDatum.parameter_length C M H datum cval clause c member theta);apply StoredContainerLeaf.strip_prefix. }
  rewrite first in second;inversion second;reflexivity.
Qed.
Theorem parameters:forall psi base ps,length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  StoredLfpDatum.ParameterSat C M H datum(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))
    (HoleMonotonicity.consList ps base).
Proof.
  intros psi base ps size satisfied.
  destruct(StoredConstructorReading.common_levels C M H datum env c j cv np nf entry c member)
    as[former[caps[found common]]].
  pose(nu:=Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv))).
  pose proof(StoredLfpDatum.parameter_sat C M H datum cval clause c member psi _ satisfied)as own.
  pose proof(FittedSpine.fixed(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    _ ps base ltac:(rewrite(StoredLfpDatum.parameter_length C M H datum cval clause c member psi),count;exact size)own)as fitted.
  assert(current:HoleMonotonicity.SpineFit cval env psi base(StoredLfpDatum.ownParams datum c nu)ps).
  { rewrite <-(own_parameters psi nu).
    apply(StoredParameterFit.transport(StoredLfpDatum.frozenValues datum)cval(StoredLfpDatum.frozenEnv datum)env psi psi(fun e=>e));[|rewrite map_id;exact fitted].
    intros e inside rho;symmetry;apply(StoredSyntaxDomains.reading C M H env cval datum syntax c member psi e);apply in_or_app;left;exact inside. }
  pose proof(StoredParameterFit.specialized C M H env cval datum clause signature syntax c former caps(map LParam(cv_lparams former))
    psi base ps member found ltac:(rewrite length_map;reflexivity))as specialized.
  rewrite common in specialized;fold nu in specialized;apply specialized.
  assert(mapped:map(instantiateLevels(cv_lparams cv)(map LParam(cv_lparams cv)))(StoredLfpDatum.ownParams datum c nu)=
    StoredLfpDatum.ownParams datum c nu).
  { transitivity(map(fun e:Expr=>e)(StoredLfpDatum.ownParams datum c nu));[apply map_ext;intro e;apply BlockHoleFacts.instantiateLevels_identity|apply map_id]. }
  rewrite mapped;exact current.
Qed.
Theorem sort:forall psi,StoredLfpDatum.level datum(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))=
  StoredLfpDatum.level datum psi.
Proof.
  intro psi;pose(nu:=Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv))).
  destruct(StoredConstructorReading.common_levels C M H datum env c j cv np nf entry c member)
    as[former[caps[found common]]].
  destruct(StoredFormerSyntax.telescope env cval datum syntax c member)
    as[former'[caps'[found'[bounded[closed[declared[supported shapes]]]]]]].
  rewrite found in found';inversion found';subst former' caps'.
  destruct(shapes psi)as[s[shape level]];destruct(shapes nu)as[s'[shape' level']].
  assert(s=s').
  { pose proof(f_equal StoredDeclaredRestriction.sortTail shape)as first.
    pose proof(f_equal StoredDeclaredRestriction.sortTail shape')as second.
    rewrite StoredDeclaredRestriction.telescope in first,second;congruence. }
  subst s';rewrite shape,common in declared.
  pose proof(proj2(StoredDeclaredRestriction.telescope_defined _ _ _ declared))as sortDeclared.
  change(Level_allParamsDefined(cv_lparams cv)s=true)in sortDeclared.
  fold nu;rewrite <-level',<-level;unfold nu;apply StoredDeclaredRestriction.level;exact sortDeclared.
Qed.
End Restriction.
End StoredConstructorRestriction.
Print Assumptions StoredConstructorRestriction.parameters.
Print Assumptions StoredConstructorRestriction.sort.
