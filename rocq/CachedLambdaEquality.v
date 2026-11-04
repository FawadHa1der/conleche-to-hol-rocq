(** Actual cached lambda-telescope equality. Consecutive opened lambdas
    recurse at depth+1, equal opened pairs exit early, and exhausted peeling
    hands off to the full source body/type certificate. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreReduction CoreDefEq CoreKnot
  CoreFuelMonotonicity ResultRefinement EqualityRefinement SourceFrame CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedLambdaInner CachedOpenedComparison.
Unset Implicit Arguments.
Module CachedLambdaEquality.
Import BlockInstallation CoreLiterals SourceFrame CachedState CachedInvariant ResultRefinement.
Fixpoint lamsI mode r fuel d A1 B1 A2 B2:CheckCM bool:=
  CachedOpenedComparison.prefixI r d(fun b1 b2=>match fuel,b1,b2 with
    |S n,ELam A b,ELam A' b'=>if eqExpr b1 b2 then retC true else lamsI mode r n(S d)A b A' b'
    |_,_,_=>CachedLambdaInner.innerI mode r d b1 b2 end)A1 B1 A2 B2.
Lemma pure_prefix:forall mode r env fuel d A1 B1 A2 B2,
  CoreDefEq.defeqLams mode r env fuel d A1 B1 A2 B2=
  CachedOpenedComparison.prefix r env d(fun b1 b2=>match fuel,b1,b2 with
    |S n,ELam A b,ELam A' b'=>if eqExpr b1 b2 then ret true else CoreDefEq.defeqLams mode r env n(S d)A b A' b'
    |_,_,_=>CoreDefEq.defeqLamsInner mode r env d b1 b2 end)A1 B1 A2 B2.
Proof. intros;destruct fuel;reflexivity. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem simulation:forall peel s d A1 B1 A2 B2 v out,CSOK mode env s ->
  Frame d(ELam A1 B1) ->Frame d(ELam A2 B2) ->lamsI mode r peel d A1 B1 A2 B2 s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreDefEq.defeqLams mode(CoreKnot.pureKnot mode fuel)env peel d A1 B1 A2 B2=ret v.
Proof.
  induction peel as[|peel ih];intros s d A1 B1 A2 B2 v out hs h1 h2 hr;setoid_rewrite pure_prefix.
  - eapply CachedOpenedComparison.simulation;[exact calls| | |exact hs|exact h1|exact h2|exact hr].
    + intros f F h a b;apply EqualityRefinement.lambda_inner;apply CoreFuelMonotonicity.all_slots;exact h.
    + intros;eapply CachedLambdaInner.simulation;[exact calls|exact H|exact H0|exact H1|exact H2].
  - eapply CachedOpenedComparison.simulation;[exact calls| | |exact hs|exact h1|exact h2|exact hr].
    + intros f F h a b;destruct a;destruct b;try(apply EqualityRefinement.lambda_inner;apply CoreFuelMonotonicity.all_slots;exact h).
      destruct(eqExpr(ELam a1 a2)(ELam b1 b2));[apply reflexive|].
      apply EqualityRefinement.lambdas;apply CoreFuelMonotonicity.all_slots;exact h.
    + intros post a b value final hp ha hb hrun;destruct a;destruct b;
        try(eapply CachedLambdaInner.simulation;[exact calls|exact hp|exact ha|exact hb|exact hrun]).
      destruct(eqExpr(ELam a1 a2)(ELam b1 b2));
        [inversion hrun;subst;split;[exact hp|exists 0;reflexivity]|].
      exact(ih post(S d)a1 a2 b1 b2 value final hp ha hb hrun).
Qed.
End Simulation.
End CachedLambdaEquality.
Print Assumptions CachedLambdaEquality.simulation.
