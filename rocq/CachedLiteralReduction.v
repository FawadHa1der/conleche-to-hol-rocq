(** Actual literal conversion before major preparation and projection. The
    string's recursive normalization preserves its real cache successor;
    Nat conversion is pure and uses the indexed declaration-shape guard. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreLiterals CoreReduction CoreKnot
  SourceFrame SourceConstants SourceLiteral CachedState CachedInvariant CachedCoreCalls
  CachedFramedCalls CachedIndexedInference.
Import ListNotations.
Unset Implicit Arguments.
Module CachedLiteralReduction.
Import BlockInstallation SourceFrame CachedState CachedInvariant.
Definition litToCtorIfNatI fe e:CheckCM Expr:=retC(match e with
  |ELit(LitNat n)=>if CachedIndexedInference.natLitSupportedF fe then natLitToConstructor n else e|_=>e end).
Definition litMajorToCtorI r fe d e:CheckCM Expr:=match e with
  |ELit(LitStr str)=>if CachedIndexedInference.strLitSupportedF fe then
    CachedCoreCalls.whnf r d(strLitToConstructor str)else retC e
  |_=>litToCtorIfNatI fe e end.
Definition projLitToCtorI r fe d e:CheckCM Expr:=match e with
  |ELit(LitStr str)=>if CachedIndexedInference.strLitSupportedF fe then
    CachedCoreCalls.whnf r d(strLitToConstructor str)else retC e
  |_=>retC e end.
Lemma nat_frame:forall d n,Frame d(natLitToConstructor n).
Proof. intros;destruct(SourceLiteral.nat_closed n);apply SourceConstants.closed_frame;assumption. Qed.
Lemma str_frame:forall d str,Frame d(strLitToConstructor str).
Proof. intros;destruct(SourceLiteral.str_closed str);apply SourceConstants.closed_frame;assumption. Qed.
Theorem nat_effect:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n) ->
  forall e s,litToCtorIfNatI fe e s=ret(CoreLiterals.litToCtorIfNat env e,s).
Proof.
  intros fe env lookup e s;unfold litToCtorIfNatI,CoreLiterals.litToCtorIfNat.
  destruct e;try reflexivity;destruct l;try reflexivity.
  rewrite(proj1(CachedIndexedInference.literals fe env lookup));reflexivity.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem major_simulation:forall s d e v out,CSOK mode env s ->Frame d e ->
  litMajorToCtorI r fe d e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
  CoreLiterals.litMajorToCtor(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d e=ret v.
Proof.
  intros s d e v out hs he hr;destruct e;try(inversion hr;subst;split;[exact hs|split;[exact he|exists 0;reflexivity]]).
  destruct l;cbn[litMajorToCtorI CoreLiterals.litMajorToCtor]in *.
  - rewrite(nat_effect fe env lookup)in hr;inversion hr;subst.
    split;[exact hs|split;[|exists 0;reflexivity]].
    unfold CoreLiterals.litToCtorIfNat;destruct(CoreLiterals.natLitSupported env);[apply nat_frame|exact he].
  - rewrite(proj2(CachedIndexedInference.literals fe env lookup))in hr.
    destruct(CoreLiterals.strLitSupported env).
    + destruct(CachedFramedCalls.normal mode env r calls s d(strLitToConstructor l)hs(str_frame d l)v out hr)as[ho[hf[f hp]]].
      split;[exact ho|split;[exact hf|exists f;exact hp]].
    + inversion hr;subst;split;[exact hs|split;[exact he|exists 0;reflexivity]].
Qed.
Theorem projection_simulation:forall s d e v out,CSOK mode env s ->Frame d e ->
  projLitToCtorI r fe d e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
  CoreLiterals.projLitToCtor(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d e=ret v.
Proof.
  intros s d e v out hs he hr;destruct e;try(inversion hr;subst;split;[exact hs|split;[exact he|exists 0;reflexivity]]).
  destruct l;cbn[projLitToCtorI CoreLiterals.projLitToCtor]in *.
  - inversion hr;subst;split;[exact hs|split;[exact he|exists 0;reflexivity]].
  - rewrite(proj2(CachedIndexedInference.literals fe env lookup))in hr.
    destruct(CoreLiterals.strLitSupported env).
    + destruct(CachedFramedCalls.normal mode env r calls s d(strLitToConstructor l)hs(str_frame d l)v out hr)as[ho[hf[f hp]]].
      split;[exact ho|split;[exact hf|exists f;exact hp]].
    + inversion hr;subst;split;[exact hs|split;[exact he|exists 0;reflexivity]].
Qed.
End Simulation.
End CachedLiteralReduction.
Print Assumptions CachedLiteralReduction.major_simulation.
Print Assumptions CachedLiteralReduction.projection_simulation.
