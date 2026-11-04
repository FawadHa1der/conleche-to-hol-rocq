(** Actual quick cached equality: structural identity, universes, literals,
    dependent Pi comparison and the lambda telescope. The source's early
    exits and full/IO certificate distinction remain intact. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality LevelCompare BlockInstall CoreLiterals CoreReduction CoreDefEq CoreKnot
  ResultRefinement CoreFuelMonotonicity SourceFrame SourceReduction CachedState CachedInvariant CachedCoreCalls
  CachedFramedCalls CachedLevels CachedSyntaxEffects CachedOpenedComparison CachedLambdaEquality.
Unset Implicit Arguments.
Module CachedQuickEquality.
Import BlockInstallation CoreLiterals SourceFrame CachedState CachedInvariant ResultRefinement.
Local Opaque CoreDefEq.lamsFuel.
Definition levelI u v:CheckCM bool:=bindC(CachedLevels.isEquivLM u v)(fun o=>fun s=>
  b<-liftFueled UniverseMismatch o;;ret(b,s)).
Definition piI r d A1 B1 A2 B2:=CachedOpenedComparison.prefixI r d
  (fun b1 b2=>CachedCoreCalls.defeq r(S d)b1 b2)A1 B1 A2 B2.
Definition quickI mode r d a b:CheckCM(option bool):=
  if eqExpr a b then retC(Some true)else match a,b with
  |ESort u,ESort v=>bindC(levelI u v)(fun ok=>retC(Some ok))
  |ELit l1,ELit l2=>retC(Some(if literal_eq_dec l1 l2 then true else false))
  |EForall A1 B1,EForall A2 B2=>bindC(piI r d A1 B1 A2 B2)(fun ok=>retC(Some ok))
  |ELam A1 B1,ELam A2 B2=>bindC(CachedLambdaEquality.lamsI mode r CoreDefEq.lamsFuel d A1 B1 A2 B2)(fun ok=>retC(Some ok))
  |_,_=>retC None end.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma levels:forall s u v answer out,CSOK mode env s ->levelI u v s=ret(answer,out) ->
  CSOK mode env out /\liftFueled UniverseMismatch(UniverseCompare.isEquiv u v)=ret answer.
Proof.
  intros s u v answer out hs hr;unfold levelI,bindC in hr;apply bind_ok in hr as[[o post][hc hr]];cbn[fst snd]in hr.
  destruct(CachedSyntaxEffects.equivalence mode env s u v o post hs hc)as[hp ho];subst o.
  apply bind_ok in hr as[b[hb hr]];inversion hr;subst;auto.
Qed.
Lemma pi_simulation:forall s d A1 B1 A2 B2 v out,CSOK mode env s ->
  Frame d(EForall A1 B1) ->Frame d(EForall A2 B2) ->piI r d A1 B1 A2 B2 s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CachedOpenedComparison.prefix(CoreKnot.pureKnot mode fuel)env d
    (fun b1 b2=>CoreReduction.defeq(CoreKnot.pureKnot mode fuel)env(S d)b1 b2)A1 B1 A2 B2=ret v.
Proof.
  intros s d A1 B1 A2 B2 v out hs h1 h2 hr;eapply CachedOpenedComparison.simulation;
    [exact calls| | |exact hs| | |exact hr].
  - intros f F h a b;apply equal_refines;apply CoreFuelMonotonicity.all_slots;exact h.
  - intros;eapply CachedFramedCalls.comparison;[exact calls|exact H|exact H0|exact H1|exact H2].
  - apply SourceReduction.frame_lam;apply SourceReduction.frame_pi;exact h1.
  - apply SourceReduction.frame_lam;apply SourceReduction.frame_pi;exact h2.
Qed.
Theorem simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->quickI mode r d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreDefEq.quickDefEq mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold quickI in hr;unfold CoreDefEq.quickDefEq.
  destruct(eqExpr a b);[inversion hr;subst;split;[exact hs|exists 0;reflexivity]|].
  destruct a;destruct b;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  - unfold bindC in hr;apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr;inversion hr;subst.
    destruct(levels s l l0 ok out hs hc)as[ho hp];split;[exact ho|exists 0];rewrite hp;reflexivity.
  - unfold bindC in hr;apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr;inversion hr;subst.
    destruct(CachedLambdaEquality.simulation mode env r calls CoreDefEq.lamsFuel s d a1 a2 b1 b2 ok out hs ha hb hc)as[ho[f hp]].
    split;[exact ho|exists f];rewrite hp;reflexivity.
  - unfold bindC in hr;apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr;inversion hr;subst.
    destruct(pi_simulation s d a1 a2 b1 b2 ok out hs ha hb hc)as[ho[f hp]].
    split;[exact ho|exists f];unfold CachedOpenedComparison.prefix in hp.
    apply bind_ok in hp as[domain[hd hp]];rewrite hd;cbn[bind ret];destruct domain.
    + rewrite hp;reflexivity.
    + inversion hp;reflexivity.
Qed.
End Simulation.
End CachedQuickEquality.
Print Assumptions CachedQuickEquality.simulation.
