(** Actual cached structure eta certificate after the opposite term's type
    is normalized. It retains every metadata/level guard and compares
    constructor parameters before the corresponding projection fields. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex MajorPreparation CoreReduction CoreCertificates CoreKnot
  ResultRefinement IotaRefinement CoreFuelMonotonicity SourceFrame CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedMajorGuards CachedIotaLists CachedFireCheck.
Import ListNotations.
Unset Implicit Arguments.
Module CachedStructureBody.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition etaWithI r fe d a b wtb:CheckCM bool:=match getAppFn a with
  |EConst c us=>match SourceIndex.find fe c with
    |Some(CICtor cvc cnP cnF)=>if length(getAppArgs a)=?cnP+cnF then match getAppFn wtb with
      |EConst T us'=>match SourceIndex.find fe T with
        |Some(CIInd cvT caps)=>if caps_eta caps&&Name_eqb(caps_etaCtor caps)c&&
          negb(Name_mem T reservedBasisNames)&&negb(Name_mem c reservedBasisNames)&&
          (length(getAppArgs wtb)=?caps_etaParams caps)&&(length us'=?length(cv_lparams cvT))&&
          CoreCertificates.namesEq(cv_lparams cvc)(cv_lparams cvT)&&CachedMajorGuards.towerSlotsAllF fe T(caps_etaFields caps)then
          bindC(CachedFireCheck.levelListI us us')(fun ul=>if ul then
          bindC(CachedIotaLists.defEqListI r d(firstn(caps_etaParams caps)(getAppArgs a))(getAppArgs wtb))(fun ps=>if ps then
          bindC(CachedMajorGuards.projNodesI T b(seq 0(caps_etaFields caps)))(fun projs=>
            CachedIotaLists.defEqListI r d(skipn(caps_etaParams caps)(getAppArgs a))projs)
          else retC false)else retC false)else retC false
        |_=>retC false end|_=>retC false end else retC false
    |_=>retC false end|_=>retC false end.
Lemma projections_frame:forall d T b n,Frame d b ->Forall(Frame d)(MajorPreparation.etaProjs T b n).
Proof. intros;apply Forall_map,Forall_forall;intros;exact H. Qed.
Theorem simulation:forall mode env fe r,
  (forall n,SourceIndex.find fe n=Env_find env n) ->(forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->
  CachedFramedCalls.Related mode env r ->forall s d a b wtb v out,CSOK mode env s ->Frame d a ->Frame d b ->Frame d wtb ->
  etaWithI r fe d a b wtb s=ret(v,out) ->CSOK mode env out /\exists fuel,
  CoreCertificates.structEtaCertWith(CoreKnot.pureKnot mode fuel)env d a b wtb=ret v.
Proof.
  intros mode env fe r lookup projections calls s d a b wtb v out hs ha hb ht hr.
  unfold etaWithI in hr;unfold CoreCertificates.structEtaCertWith.
  destruct(getAppFn a);try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  rewrite lookup in hr;destruct(Env_find env n)as[ci|];[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  destruct ci;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct(length(getAppArgs a)=?numParams+numFields);[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  destruct(getAppFn wtb);try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  rewrite lookup in hr;destruct(Env_find env n0)as[ci|];[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  destruct ci;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  rewrite(CachedMajorGuards.tower fe env projections)in hr.
  destruct(caps_eta caps&&Name_eqb(caps_etaCtor caps)n&&negb(Name_mem n0 reservedBasisNames)&&
    negb(Name_mem n reservedBasisNames)&&(length(getAppArgs wtb)=?caps_etaParams caps)&&
    (length l0=?length(cv_lparams val0))&&CoreCertificates.namesEq(cv_lparams val)(cv_lparams val0)&&
    MajorPreparation.towerSlotsAll env n0(caps_etaFields caps));[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  unfold bindC in hr;apply bind_ok in hr as[[ul s1][hl hr]];cbn[fst snd]in hr.
  destruct(CachedFireCheck.level_list mode env s l l0 ul s1 hs hl)as[hs1 hlevel].
  destruct ul;[|inversion hr;subst;split;[exact hs1|exists 0;rewrite hlevel;reflexivity]].
  apply bind_ok in hr as[[ps s2][hp hr]];cbn[fst snd]in hr.
  destruct(CachedIotaLists.list_comparison mode env r calls(firstn(caps_etaParams caps)(getAppArgs a))(getAppArgs wtb)s1 d ps s2 hs1
    (CachedFireCheck.take_frames d(getAppArgs a)(CachedIotaLists.args_frame d a ha)_)(CachedIotaLists.args_frame d wtb ht)hp)as[hs2[fp hparams]].
  destruct ps.
  - rewrite CachedMajorGuards.projection_nodes in hr;cbn[bind ret fst snd]in hr.
    destruct(CachedIotaLists.list_comparison mode env r calls(skipn(caps_etaParams caps)(getAppArgs a))
      (MajorPreparation.etaProjs n0 b(caps_etaFields caps))s2 d v out hs2
      (CachedIotaLists.skip_frames d(getAppArgs a)(CachedIotaLists.args_frame d a ha)_)(projections_frame d n0 b(caps_etaFields caps)hb)hr)as[ho[ff hfields]].
    split;[exact ho|exists(Nat.max fp ff)];rewrite hlevel;cbn[bind ret];unfold CoreCertificates.defEqList.
    rewrite(IotaRefinement.list_equality _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fp(Nat.max fp ff)(Nat.le_max_l fp ff)mode))_ _ env d true hparams);cbn[bind ret].
    exact(IotaRefinement.list_equality _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots ff(Nat.max fp ff)(Nat.le_max_r fp ff)mode))_ _ env d v hfields).
  - inversion hr;subst;split;[exact hs2|exists fp];rewrite hlevel;cbn[bind ret];unfold CoreCertificates.defEqList;rewrite hparams;reflexivity.
Qed.
End CachedStructureBody.
Print Assumptions CachedStructureBody.simulation.
