(** Cached structure eta/unit wrappers with actual IO type normalization.
    Constructor shape is tested before eta inference; unit comparison rejects
    normalized Pi types before comparing the two types. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreCertificates CoreKnot
  CoreFuelMonotonicity ResultRefinement CertificateRefinement SourceFrame CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedGuards CachedMajorTypes CachedProofIrrelevance CachedStructureBody.
Unset Implicit Arguments.
Module CachedStructureCertificates.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition etaI r fe d a b:CheckCM bool:=if CachedGuards.etaCtorShapeC fe a then
  bindC(CachedMajorTypes.typeI r d b)(CachedStructureBody.etaWithI r fe d a b)else retC false.
Definition unitWithI r fe d wta b:CheckCM bool:=match getAppFn wta with
  |EConst T us=>match SourceIndex.find fe T with
    |Some(CIInd cv caps)=>if caps_unitlike caps&&negb(Name_mem T reservedBasisNames)&&
      (length(getAppArgs wta)=?caps_unitParams caps)&&(length us=?length(cv_lparams cv))then
      bindC(CachedMajorTypes.typeI r d b)(fun wtb=>match wtb with EForall _ _=>retC false|_=>CachedCoreCalls.defeq r d wta wtb end)
      else retC false|_=>retC false end|_=>retC false end.
Definition unitWith r env d wta b:Result bool:=match getAppFn wta with
  |EConst T us=>match Env_find env T with
    |Some(CIInd cv caps)=>if caps_unitlike caps&&negb(Name_mem T reservedBasisNames)&&
      (length(getAppArgs wta)=?caps_unitParams caps)&&(length us=?length(cv_lparams cv))then
      bind(CachedMajorTypes.typePure r env d b)(fun wtb=>match wtb with EForall _ _=>ret false|_=>CoreReduction.defeq r env d wta wtb end)
      else ret false|_=>ret false end|_=>ret false end.
Definition unitI r fe d a b:=bindC(CachedMajorTypes.typeI r d a)(fun wta=>unitWithI r fe d wta b).
Lemma bind_congr:forall A B(p:Result A)(f g:A->Result B),(forall a,f a=g a) ->bind p f=bind p g.
Proof. intros A B[err|v]f g h;[reflexivity|apply h]. Qed.
Lemma unit_reference:forall r env d a b,
  bind(CachedMajorTypes.typePure r env d a)(fun wta=>unitWith r env d wta b)=CoreCertificates.structUnitCert r env d a b.
Proof.
  intros;unfold CachedMajorTypes.typePure,CoreCertificates.structUnitCert;
    rewrite CachedProofIrrelevance.bind_assoc;apply bind_congr;intro ta;apply bind_congr;intro wta.
  unfold unitWith;destruct(getAppFn wta);try reflexivity.
  destruct(Env_find env n)as[ci|];[destruct ci|];try reflexivity.
  destruct(caps_unitlike caps&&negb(Name_mem n reservedBasisNames)&&
    (length(getAppArgs wta)=?caps_unitParams caps)&&(length l=?length(cv_lparams val)));[|reflexivity].
  unfold CachedMajorTypes.typePure;rewrite CachedProofIrrelevance.bind_assoc;reflexivity.
Qed.
Lemma unitWith_refines:forall p q,CallsRefine p q ->forall env d a b,Refines(unitWith p env d a b)(unitWith q env d a b).
Proof.
  intros;unfold unitWith,CachedMajorTypes.typePure;steps.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem eta_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->etaI r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreCertificates.structEtaCert(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold etaI in hr;unfold CoreCertificates.structEtaCert.
  rewrite(proj2(proj2(proj2(CachedGuards.heads_correspond fe env lookup a))))in hr.
  destruct(CoreCertificates.etaCtorShape env a);[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  unfold bindC in hr;apply bind_ok in hr as[[wtb post][ht hr]];cbn[fst snd]in hr.
  destruct(CachedMajorTypes.simulation mode env r calls s d b wtb post hs hb ht)as[hp[hft[ft hpt]]].
  destruct(CachedStructureBody.simulation mode env fe r lookup projections calls post d a b wtb v out hp ha hb hft hr)as[ho[fb hpb]].
  split;[exact ho|exists(Nat.max ft fb)].
  rewrite <-CachedProofIrrelevance.bind_assoc.
  change((w<-CachedMajorTypes.typePure(CoreKnot.pureKnot mode(Nat.max ft fb))env d b;;
    CoreCertificates.structEtaCertWith(CoreKnot.pureKnot mode(Nat.max ft fb))env d a b w)=ret v).
  rewrite(CachedMajorTypes.monotone ft(Nat.max ft fb)(Nat.le_max_l ft fb)mode env d b wtb hpt);cbn[bind ret].
  exact(CertificateRefinement.structure_with _ _(CoreFuelMonotonicity.all_slots fb(Nat.max ft fb)(Nat.le_max_r ft fb)mode)env d a b wtb v hpb).
Qed.
Lemma unit_with_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->unitWithI r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,unitWith(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold unitWithI in hr;unfold unitWith.
  destruct(getAppFn a);try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  rewrite lookup in hr;destruct(Env_find env n)as[ci|];[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  destruct ci;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct(caps_unitlike caps&&negb(Name_mem n reservedBasisNames)&&
    (length(getAppArgs a)=?caps_unitParams caps)&&(length l=?length(cv_lparams val)));
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  unfold bindC in hr;apply bind_ok in hr as[[wtb post][ht hr]];cbn[fst snd]in hr.
  destruct(CachedMajorTypes.simulation mode env r calls s d b wtb post hs hb ht)as[hp[hft[ft hpt]]].
  destruct wtb;try(solve[inversion hr;subst;split;[exact hp|exists ft;rewrite hpt;reflexivity]]).
  all:destruct(CachedFramedCalls.comparison mode env r calls post d a _ hp ha hft v out hr)as[ho[fc hpc]].
  all:split;[exact ho|exists(Nat.max ft fc)].
  all:rewrite(CachedMajorTypes.monotone ft(Nat.max ft fc)(Nat.le_max_l ft fc)mode env d b _ hpt);cbn[bind ret].
  all:exact(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max ft fc)(Nat.le_max_r ft fc)mode)env d a _ v hpc).
Qed.
Theorem unit_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->unitI r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreCertificates.structUnitCert(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold unitI,bindC in hr.
  apply bind_ok in hr as[[wta post][ht hr]];cbn[fst snd]in hr.
  destruct(CachedMajorTypes.simulation mode env r calls s d a wta post hs ha ht)as[hp[hft[ft hpt]]].
  destruct(unit_with_simulation post d wta b v out hp hft hb hr)as[ho[fu hpu]].
  split;[exact ho|exists(Nat.max ft fu)];rewrite <-unit_reference.
  rewrite(CachedMajorTypes.monotone ft(Nat.max ft fu)(Nat.le_max_l ft fu)mode env d a wta hpt);cbn[bind ret].
  exact(unitWith_refines _ _(CoreFuelMonotonicity.all_slots fu(Nat.max ft fu)(Nat.le_max_r ft fu)mode)env d wta b v hpu).
Qed.
End Simulation.
End CachedStructureCertificates.
Print Assumptions CachedStructureCertificates.eta_simulation.
Print Assumptions CachedStructureCertificates.unit_simulation.
