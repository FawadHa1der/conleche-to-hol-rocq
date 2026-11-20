(** The actual complete iota firing certificate and stored RHS execution.
    A failed level comparison is a source decline; a false certificate is
    an ordinary reduction miss. Stored RHS failures keep their own payload. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex LevelCompare IotaExecution
 CachedFireCheck CachedIotaPrepared
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEffects SourceDiagnosticStored SourceDiagnosticIotaChecks.
Import ListNotations BlockInstallation IotaExecution.
Unset Implicit Arguments.
Module SourceDiagnosticFire.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module E:=SourceDiagnosticEffects.
Module I:=SourceDiagnosticIotaChecks.
Definition apps e args:=S.ret(mkAppN e args).
Definition levelsI rl lps us cvjLps:S.CheckCM(list Level):=S.ret(match rr_fire rl with
  |FireNested lvls _=>map(UniverseCompare.subst lps us)lvls
  |FirePlain=>map(fun p=>UniverseCompare.subst lps us(LParam p))cvjLps end).
Definition paramsI rl lps us args rP:S.CheckCM(list Expr):=match rr_fire rl with
  |FireNested _ pins=>I.pinArgsI lps us(firstn rP args)(rP-1)pins
  |FirePlain=>S.ret(firstn(rr_ctorParams rl)args)end.
Definition levelListI ls rs:=S.bind(E.levelList ls rs)(E.fueled UniverseMismatch).
Definition tailI r fe d cj usj mI rP cnP args margs:S.CheckCM bool:=
  S.bind(SourceDiagnosticStored.types fe cj usj)(fun ty=>
  S.bind(I.fullI r d ty margs)(fun cert=>if cert then
    I.indexI r d mI rP cnP ty margs(skipn rP(firstn mI args))else S.ret false)).
Definition fireCheckI mode r fe d cv mI rP rl cj cvj us usj args margs:S.CheckCM bool:=
  if verifiedChecks mode then
    S.bind(levelsI rl(cv_lparams cv)us(cv_lparams cvj))(fun cmpLvls=>
    if CachedFireCheck.case3F fe rl cvj cmpLvls then
      S.bind(levelListI usj cmpLvls)(fun levelOk=>if levelOk then
      S.bind(paramsI rl(cv_lparams cv)us args rP)(fun cmpArgs=>
      S.bind(I.defEqListI r d(firstn(rr_ctorParams rl)margs)cmpArgs)(fun paramsOk=>if paramsOk then
        tailI r fe d cj usj mI rP(rr_ctorParams rl)args margs else S.ret false))
      else S.ret false)
    else S.ret true)
  else S.ret true.
Definition preparedI mode r fe d c cv mI rP rules us args major:S.CheckCM(option Expr):=
  match getAppFn major with
  |EConst cj usj=>match SourceIndex.find fe cj with
    |Some(CICtor cvj _ _)=>match find(fun rl=>Name_eqb(rr_ctor rl)cj)rules with
      |Some rl=>let margs:=getAppArgs major in
        if length margs=?rr_ctorParams rl+rr_nfields rl then
          S.bind(fireCheckI mode r fe d cv mI rP rl cj cvj us usj args margs)(fun ok=>if ok then
            S.bind(SourceDiagnosticStored.rules fe c cj us)(fun rhs=>
            S.bind(apps rhs(firstn rP args++skipn(rr_ctorParams rl)margs))(fun red=>S.ret(Some red)))
            else S.ret None)
          else S.ret None|None=>S.ret None end
    |_=>S.ret None end|_=>S.ret None end.

Theorem levels_refine rl lps us cvjLps:S.Refines(levelsI rl lps us cvjLps)(CachedFireCheck.levelsI rl lps us cvjLps).
Proof. intro s;reflexivity. Qed.
Theorem params_refine rl lps us args rP:S.Refines(paramsI rl lps us args rP)(CachedFireCheck.paramsI rl lps us args rP).
Proof. unfold paramsI,CachedFireCheck.paramsI;destruct(rr_fire rl);[apply S.ret_refines|apply I.pins_refine]. Qed.
Theorem list_refine ls rs:S.Refines(levelListI ls rs)(CachedFireCheck.levelListI ls rs).
Proof. unfold levelListI,CachedFireCheck.levelListI;apply S.bind_refines;[apply E.list_refines|intro;apply E.fueled_refines]. Qed.
Theorem tail_refines r q fe d cj usj mI rP cnP args margs:C.Related r q->
 S.Refines(tailI r fe d cj usj mI rP cnP args margs)(CachedFireCheck.tailI q fe d cj usj mI rP cnP args margs).
Proof.
 intro Same;unfold tailI,CachedFireCheck.tailI;apply S.bind_refines;[apply SourceDiagnosticStored.types_refine|intro ty].
 apply S.bind_refines;[apply I.full_refines;exact Same|intros[];[apply I.index_refines;exact Same|apply S.ret_refines]].
Qed.
Theorem fire_refines mode r q fe d cv mI rP rl cj cvj us usj args margs:C.Related r q->
 S.Refines(fireCheckI mode r fe d cv mI rP rl cj cvj us usj args margs)(CachedFireCheck.fireCheckI mode q fe d cv mI rP rl cj cvj us usj args margs).
Proof.
 intro Same;unfold fireCheckI,CachedFireCheck.fireCheckI;destruct(verifiedChecks mode);[|apply S.ret_refines].
 apply S.bind_refines;[apply levels_refine|intro cmpLvls].
 destruct(CachedFireCheck.case3F fe rl cvj cmpLvls);[|apply S.ret_refines].
 apply S.bind_refines;[apply list_refine|intros[];[|apply S.ret_refines]].
 apply S.bind_refines;[apply params_refine|intro cmpArgs].
 apply S.bind_refines;[apply I.list_refines;exact Same|intros[];[apply tail_refines;exact Same|apply S.ret_refines]].
Qed.
Theorem prepared_refines mode r q fe d c cv mI rP rules us args major:C.Related r q->
 S.Refines(preparedI mode r fe d c cv mI rP rules us args major)(CachedIotaPrepared.preparedI mode q fe d c cv mI rP rules us args major).
Proof.
 intro Same;unfold preparedI,CachedIotaPrepared.preparedI.
 destruct(getAppFn major);try apply S.ret_refines.
 destruct(SourceIndex.find fe n)as[ci|];[destruct ci|];try apply S.ret_refines.
 destruct(find(fun rl=>Name_eqb(rr_ctor rl)n)rules)as[rl|];[|apply S.ret_refines].
 destruct(length(getAppArgs major)=?rr_ctorParams rl+rr_nfields rl);[|apply S.ret_refines].
 apply S.bind_refines;[apply fire_refines;exact Same|intros[];[|apply S.ret_refines]].
 apply S.bind_refines;[apply SourceDiagnosticStored.rules_refine|intro rhs].
 apply S.bind_refines;[intro s;reflexivity|intro;apply S.ret_refines].
Qed.
End SourceDiagnosticFire.
Print Assumptions SourceDiagnosticFire.fire_refines.
Print Assumptions SourceDiagnosticFire.prepared_refines.
