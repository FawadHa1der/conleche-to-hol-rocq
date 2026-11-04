(** Actual cached prepared iota firing. Constructor/rule selection and the
    rule RHS memo are connected to the same indexed recursor entry. Syntax
    scopes supply every query frame, including nested parameter pins. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution CoreReduction CoreKnot
  SourceFrame SourceScopes CachedState CachedInvariant CachedStored CachedStoredEffects CachedCoreCalls
  CachedFramedCalls CachedPrimitiveSyntax CachedFireCheck CachedStoredFrames CachedIotaLists.
Import ListNotations.
Unset Implicit Arguments.
Module CachedIotaPrepared.
Import BlockInstallation SourceFrame CachedState CachedInvariant IotaExecution.
Definition preparedI mode r fe d c cv mI rP rules us args major:CheckCM(option Expr):=
  match getAppFn major with
  |EConst cj usj=>match SourceIndex.find fe cj with
    |Some(CICtor cvj _ _)=>match find(fun rl=>Name_eqb(rr_ctor rl)cj)rules with
      |Some rl=>let margs:=getAppArgs major in
        if length margs=?rr_ctorParams rl+rr_nfields rl then
          bindC(CachedFireCheck.fireCheckI mode r fe d cv mI rP rl cj cvj us usj args margs)(fun ok=>if ok then
            bindC(CachedStored.ruleRhsAtM fe c cj us)(fun rhs=>
            bindC(CachedPrimitiveSyntax.mkAppNM rhs(firstn rP args++skipn(rr_ctorParams rl)margs))(fun red=>retC(Some red)))
            else retC None)
          else retC None|None=>retC None end
    |_=>retC None end|_=>retC None end.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules_scope:CachedStoredFrames.RulesScope env.
Theorem simulation:forall s d c cv mI rP rules us args major v out,
  Env_find env c=Some(CIRec cv mI rP rules) ->length args=mI+1 ->CSOK mode env s ->
  Forall(Frame d)args ->Frame d major ->preparedI mode r fe d c cv mI rP rules us args major s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
  iotaPrepared mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d cv mI rP rules us args major=ret v.
Proof.
  intros s d c cv mI rP rules us args major v out hrec hlen hs ha hm hr.
  unfold preparedI in hr;unfold iotaPrepared.
  destruct(getAppFn major);try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  rewrite lookup in hr;destruct(Env_find env n)as[ci|]eqn:hctor;
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  destruct ci;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct(find(fun rl=>Name_eqb(rr_ctor rl)n)rules)as[rl|]eqn:hfind;
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  destruct(length(getAppArgs major)=?rr_ctorParams rl+rr_nfields rl);
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  pose proof(proj1(find_some _ _ hfind))as hin.
  pose proof(CachedStoredFrames.stored_type env scopes n _ hctor d l)as hty.
  pose proof(CachedStoredFrames.comparands env rules_scope c cv mI rP rules hrec rl hin d us(cv_lparams val)args hlen ha)as hcmp.
  unfold bindC in hr;apply bind_ok in hr as[[ok s1][hc hr]];cbn[fst snd]in hr.
  destruct(CachedFireCheck.simulation mode env fe r lookup calls s d cv mI rP rl n val _ _ us l args(getAppArgs major)ok s1
    hctor hs hty ha(CachedIotaLists.args_frame d major hm)hcmp hc)as[hs1[fc hpc]].
  destruct ok.
  - apply bind_ok in hr as[[rhs s2][hrr hr]];cbn[fst snd]in hr.
    destruct(CachedStoredEffects.rules mode env fe lookup s1 c n us rhs s2 hs1 hrr)as[hs2 hvalue].
    unfold CachedStored.rhsAt in hvalue;rewrite hrec,hfind in hvalue;inversion hvalue;subst rhs.
    unfold CachedPrimitiveSyntax.mkAppNM in hr;cbn[bind retC ret fst snd]in hr;inversion hr;subst.
    split;[exact hs2|exists fc];rewrite hpc;reflexivity.
  - inversion hr;subst;split;[exact hs1|exists fc];rewrite hpc;reflexivity.
Qed.
End Simulation.
End CachedIotaPrepared.
Print Assumptions CachedIotaPrepared.simulation.
