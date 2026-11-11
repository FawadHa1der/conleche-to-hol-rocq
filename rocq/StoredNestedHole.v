(** A candidate stored family inhabits the actual nested group's former
    annotation specialized at arbitrary key expressions and universes.
    The raw signature supplies all domains; parameter satisfaction supplies
    the fitting spine, and the primitive-derived family space supplies the
    candidate function membership. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame Tuple InductiveValues
  SourceFrame CachedStoredFrames NestCrestFrames StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredCanonicalHole StoredContainerLeaf FittedSpine NestedParameterReading NestedSubstitutionReading.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNestedHole.
Import BlockInstallation BlockPositivity OpenTyping.
Section Holes.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Local Abbreviation frozen:=(StoredLfpDatum.frozenEnv datum).
Local Abbreviation values:=(StoredLfpDatum.frozenValues datum).
Theorem specialized:forall m cv caps us ds ty hi phi rho base X,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  instPisWith ds(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some ty->
  Forall(SourceFrame.Frame hi)ds->
  (forall a,In a ds->WellDenoted cval env phi rho(readAt hi a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi hi rho ds in
  let params:=HoleMonotonicity.consList ps base in
  length ds=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi params)X->
  SourceFrame.Frame hi ty/\FlatPositivityMono.TypeAt cval env phi rho hi ty/\
    P.mem C(StoredLfpDatum.holeValue C M H datum psi params X m)(interp cval env phi rho(readAt hi ty)).
Proof.
  intros m cv caps us ds ty hi phi rho base X bound found run frames arguments psi ps params count satisfied candidate.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[lookup[rawBound[closed[declared[support shape]]]]]]].
  rewrite found in lookup;inversion lookup;subst other info.
  destruct(shape psi)as[s[type level]].
  assert(bounded:bvarBound(cv_type cv)=0)by(pose proof(proj1(SourceFrame.bounded_spec _ 0)rawBound);lia).
  assert(framed:SourceFrame.Frame hi ty).
  { apply(NestCrestFrames.instantiate ds(instantiateLevels(cv_lparams cv)us(cv_type cv))ty hi frames);[|exact run].
    exact(CachedStoredFrames.closed_levels hi(cv_lparams cv)us(cv_type cv)closed bounded). }
  assert(owncount:length(StoredLfpDatum.ownParams datum m psi)=length ds).
  { rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound);symmetry;exact count. }
  assert(pscount:length ps=length ds)by(unfold ps,NestedSubstitutionReading.readValues;apply length_map).
  assert(fit:HoleMonotonicity.SpineFit values frozen psi base(StoredLfpDatum.ownParams datum m psi)ps).
  { apply FittedSpine.fixed;[lia|exact(StoredLfpDatum.parameter_sat C M H datum cval clause m bound psi params satisfied)]. }
  destruct(signature m bound psi base)as[leaf[denoted member]].
  destruct(StoredCanonicalHole.sort_tail values frozen psi _ base leaf s denoted)as[rawTyped rawSort].
  rewrite <-type in rawTyped,rawSort.
  assert(strip:InductiveBlocks.stripPis(length ds)(cv_type cv)=
    Some(StoredLfpDatum.ownParams datum m psi,InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)(ESort s))).
  { rewrite type,<-owncount,StoredContainerLeaf.mkPis_append;apply StoredContainerLeaf.strip_prefix. }
  destruct(NestedParameterReading.specialized frozen values env cval(StoredFormerSyntax.frozen env cval datum syntax)
    (StoredFormerSyntax.levels env cval datum syntax)(cv_type cv)ds(StoredLfpDatum.ownParams datum m psi)
    (InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)(ESort s))ty hi(cv_lparams cv)us phi rho base
    closed bounded support strip run frames arguments rawTyped rawSort fit)as[typed equal].
  split;[exact framed|split;[exact typed|]].
  rewrite equal.
  pose proof(InductiveValues.formerValue_mem C M H values frozen psi(StoredLfpDatum.level datum psi)
    (StoredLfpDatum.width datum)(fun m=>StoredLfpDatum.indexLevel datum m psi)
    (fun m=>StoredLfpDatum.indexFields datum m psi)params X candidate m
    ltac:(pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia))as hole.
  pose proof(InductiveValues.piFields_interp C M H values frozen psi
    (StoredLfpDatum.indexFields datum m psi)params(ESort s))as reading.
  cbn[interp]in reading;rewrite level in reading.
  exact(eq_ind _ (fun z=>P.mem C(StoredLfpDatum.holeValue C M H datum psi params X m)z)hole _ reading).
Qed.
End Holes.
End StoredNestedHole.
Print Assumptions StoredNestedHole.specialized.
