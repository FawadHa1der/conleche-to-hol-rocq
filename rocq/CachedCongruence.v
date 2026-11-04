(** Cached constant and application congruence certificates used by the
    stuck-term dispatcher. Application heads precede forward-order argument
    comparison; universe exhaustion remains an error. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreCertificates CoreKnot LevelCompare
  ResultRefinement IotaRefinement CoreFuelMonotonicity SourceFrame SourceReduction SourceSpines CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedLevels CachedSyntaxEffects CachedIotaLists.
Unset Implicit Arguments.
Module CachedCongruence.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition constantsI n us n' us':CheckCM bool:=if Name_eqb n n' then
  bindC(CachedLevels.isEquivListLM us us')(fun o=>fun s=>b<-liftFueled UniverseMismatch o;;ret(b,s))else retC false.
Definition constants n us n' us':Result bool:=if Name_eqb n n' then
  liftFueled UniverseMismatch(UniverseCompare.isEquivList us us')else ret false.
Definition appsI r d a b:CheckCM bool:=if length(getAppArgs a)=?length(getAppArgs b)then
  bindC(CachedCoreCalls.defeq r d(getAppFn a)(getAppFn b))(fun ok=>if ok then
    CachedIotaLists.defEqListI r d(getAppArgs a)(getAppArgs b)else retC false)else retC false.
Definition apps r env d a b:Result bool:=if length(getAppArgs a)=?length(getAppArgs b)then
  ok<-CoreReduction.defeq r env d(getAppFn a)(getAppFn b);;if ok then
    CoreCertificates.defEqList r env d(getAppArgs a)(getAppArgs b)else ret false else ret false.
Lemma apps_refines:forall p q,CallsRefine p q ->forall env d a b,Refines(apps p env d a b)(apps q env d a b).
Proof.
  intros;unfold apps;destruct(length(getAppArgs a)=?length(getAppArgs b));[|apply reflexive].
  apply bind_refines;[apply equal_refines;assumption|intro ok;destruct ok;[|apply reflexive]].
  apply IotaRefinement.list_equality;apply checker_refines;assumption.
Qed.
Theorem constant_simulation:forall mode env s n us n' us' v out,CSOK mode env s ->
  constantsI n us n' us' s=ret(v,out) ->CSOK mode env out /\constants n us n' us'=ret v.
Proof.
  intros mode env s n us n' us' v out hs hr;unfold constantsI in hr;unfold constants.
  destruct(Name_eqb n n');[|inversion hr;subst;auto].
  unfold bindC in hr;apply bind_ok in hr as[[o post][hc hr]];cbn[fst snd]in hr.
  destruct(CachedSyntaxEffects.equivalence_list us us' mode env s o post hs hc)as[hp ho];subst o.
  apply bind_ok in hr as[b[hb hr]];inversion hr;subst;auto.
Qed.
Lemma head_frame:forall d a,Frame d a ->Frame d(getAppFn a).
Proof.
  intros d a h;pose proof(proj1(SourceSpines.frame(getAppArgs a)d(getAppFn a)))as hf.
  rewrite mkAppN_getApp in hf;exact(proj1(hf h)).
Qed.
Theorem app_simulation:forall mode env r,CachedFramedCalls.Related mode env r ->
  forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->appsI r d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,apps(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros mode env r calls s d a b v out hs ha hb hr;unfold appsI in hr;unfold apps.
  destruct(length(getAppArgs a)=?length(getAppArgs b));[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  unfold bindC in hr;apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.comparison mode env r calls s d _ _ hs(head_frame d a ha)(head_frame d b hb)ok post hc)as[hp[fc hpc]].
  destruct ok.
  - destruct(CachedIotaLists.list_comparison mode env r calls(getAppArgs a)(getAppArgs b)post d v out hp
      (CachedIotaLists.args_frame d a ha)(CachedIotaLists.args_frame d b hb)hr)as[ho[fl hpl]].
    split;[exact ho|exists(Nat.max fc fl)].
    rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fl)(Nat.le_max_l fc fl)mode)env d _ _ true hpc);cbn[bind ret].
    exact(IotaRefinement.list_equality _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fl(Nat.max fc fl)(Nat.le_max_r fc fl)mode))_ _ env d v hpl).
  - inversion hr;subst;split;[exact hp|exists fc];cbn in hpc;rewrite hpc;reflexivity.
Qed.
End CachedCongruence.
Print Assumptions CachedCongruence.app_simulation.
