(** Actual cached projection reduction, including indexed table selection,
    literal normalization, fire guards and mode-dependent telescope check. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution MajorPreparation
  CoreLiterals CoreReduction CoreKnot SourceFrame CachedState CachedInvariant CachedCoreCalls
  CachedFramedCalls CachedLiteralReduction.
Import ListNotations.
Unset Implicit Arguments.
Module CachedProjectionReduction.
Import BlockInstallation SourceFrame CachedState CachedInvariant.
Definition projCertF fe c(args:list Expr):=match SourceIndex.find fe c with
  |Some(CICtor cv _ _)=>isSome(IotaExecution.peelPis(length args)(cv_type cv))|_=>false end.
Definition projCertAtF fe(verified:bool) c args:=if verified then projCertF fe c args else true.
Definition select mode fe sn i c:option Expr:=match SourceIndex.findProj fe sn i with
  |Some entry=>match getAppFn c with
    |EConst k us=>let args:=getAppArgs c in
      if Name_eqb k(pe_ctor entry)&&(i<?pe_numFields entry)&&
        (length args=?pe_numParams entry+pe_numFields entry)&&
        (length us=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry us then
        if projCertAtF fe(verifiedChecks mode)k args then
          Some(nth(pe_numParams entry+i)args(EBVar 0))else None
      else None|_=>None end|None=>None end.
Definition reduceProjCoreI mode r fe d sn i c:CheckCM(option Expr):=
  bindC(CachedLiteralReduction.projLitToCtorI r fe d c)(fun c'=>retC(select mode fe sn i c')).
Section Correspondence.
Variables(fe:SourceIndex.Indexed)(env:Env).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Lemma certificate:forall verified c args,projCertAtF fe verified c args=CoreReduction.projCertAt env verified c args.
Proof. intros;unfold projCertAtF,CoreReduction.projCertAt;destruct verified;[unfold projCertF,CoreReduction.projCert;rewrite lookup|];reflexivity. Qed.
Lemma selected:forall mode r d sn i c w,CoreLiterals.projLitToCtor(CoreReduction.checkerOps r)env d c=ret w ->
  CoreReduction.reduceProjCore mode r env d sn i c=ret(select mode fe sn i w).
Proof.
  intros;unfold CoreReduction.reduceProjCore;rewrite H;cbn[bind ret].
  unfold select;rewrite projections;destruct(Env_findProj env sn i)as[entry|];[|reflexivity].
  destruct(getAppFn w);try reflexivity.
  rewrite certificate;destruct(Name_eqb n(pe_ctor entry)&&(i<?pe_numFields entry)&&
    (length(getAppArgs w)=?pe_numParams entry+pe_numFields entry)&&
    (length l=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry l);[|reflexivity].
  destruct(CoreReduction.projCertAt env(verifiedChecks mode)n(getAppArgs w));reflexivity.
Qed.
Theorem simulation:forall mode r,CachedFramedCalls.Related mode env r ->
  forall s d sn i c v out,CSOK mode env s ->Frame d c ->
  reduceProjCoreI mode r fe d sn i c s=ret(v,out) ->CSOK mode env out /\exists fuel,
  CoreReduction.reduceProjCore mode(CoreKnot.pureKnot mode fuel)env d sn i c=ret v.
Proof.
  intros mode r calls s d sn i c v out hs hc hr;unfold reduceProjCoreI,bindC in hr.
  apply bind_ok in hr as[[w post][hw hr]];cbn[fst snd]in hr;inversion hr;subst v post.
  destruct(CachedLiteralReduction.projection_simulation mode env fe r lookup calls s d c w out hs hc hw)as[ho[hf[f hp]]].
  split;[exact ho|exists f;apply selected;exact hp].
Qed.
End Correspondence.
End CachedProjectionReduction.
Print Assumptions CachedProjectionReduction.simulation.
