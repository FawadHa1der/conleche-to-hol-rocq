(** Shared actual Pi/lambda comparison prefix. Domains are compared before
    both bodies are opened with the second domain. The opening wrappers are
    pure; recursive comparisons retain their concrete cache successors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame SourceReduction CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedPrimitiveSyntax.
Unset Implicit Arguments.
Module CachedOpenedComparison.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition prefixI r d(next:Expr->Expr->CheckCM bool)A1 B1 A2 B2:CheckCM bool:=
  bindC(CachedCoreCalls.defeq r d A1 A2)(fun ok=>if ok then
    bindC(CachedPrimitiveSyntax.inst1M B1(EFVar d A2)0)(fun b1=>
    bindC(CachedPrimitiveSyntax.inst1M B2(EFVar d A2)0)(fun b2=>next b1 b2))else retC false).
Definition prefix r env d(next:Expr->Expr->Result bool)A1 B1 A2 B2:Result bool:=
  ok<-CoreReduction.defeq r env d A1 A2;;if ok then
    next(instantiate1 B1(EFVar d A2)0)(instantiate1 B2(EFVar d A2)0)else ret false.
Lemma frames:forall d A1 B1 A2 B2,Frame d(ELam A1 B1) ->Frame d(ELam A2 B2) ->
  Frame d A1 /\Frame d A2 /\Frame(S d)(instantiate1 B1(EFVar d A2)0) /\Frame(S d)(instantiate1 B2(EFVar d A2)0).
Proof.
  intros d A1 B1 A2 B2 h1 h2;apply SourceReduction.frame_lam in h1 as[ha1[hw1[hb1 hl1]]].
  apply SourceReduction.frame_lam in h2 as[ha2[hw2[hb2 hl2]]].
  split;[exact ha1|split;[exact ha2|split;apply frame_open;assumption]].
Qed.
Theorem simulation:forall mode env r,CachedFramedCalls.Related mode env r ->forall d next(nextPure:nat->Expr->Expr->Result bool),
  (forall f F,f<=F ->forall a b,Refines(nextPure f a b)(nextPure F a b)) ->
  (forall s a b v out,CSOK mode env s ->Frame(S d)a ->Frame(S d)b ->next a b s=ret(v,out) ->
    CSOK mode env out /\exists fuel,nextPure fuel a b=ret v) ->
  forall s A1 B1 A2 B2 v out,CSOK mode env s ->Frame d(ELam A1 B1) ->Frame d(ELam A2 B2) ->
  prefixI r d next A1 B1 A2 B2 s=ret(v,out) ->CSOK mode env out /\exists fuel,
    prefix(CoreKnot.pureKnot mode fuel)env d(nextPure fuel)A1 B1 A2 B2=ret v.
Proof.
  intros mode env r calls d next nextPure mono sim s A1 B1 A2 B2 v out hs hl1 hl2 hr.
  destruct(frames d A1 B1 A2 B2 hl1 hl2)as[ha1[ha2[hb1 hb2]]].
  unfold prefixI,bindC in hr;apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.comparison mode env r calls s d A1 A2 hs ha1 ha2 ok post hc)as[hp[fc hpc]].
  destruct ok.
  - rewrite CachedPrimitiveSyntax.inst1_wrapper in hr;cbn[bind ret fst snd]in hr.
    rewrite CachedPrimitiveSyntax.inst1_wrapper in hr;cbn[bind ret fst snd]in hr.
    destruct(sim post _ _ v out hp hb1 hb2 hr)as[ho[fr hpr]].
    split;[exact ho|exists(Nat.max fc fr)];unfold prefix.
    rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fr)(Nat.le_max_l fc fr)mode)env d A1 A2 true hpc);cbn[bind ret].
    exact(mono fr(Nat.max fc fr)(Nat.le_max_r fc fr)_ _ v hpr).
  - inversion hr;subst;split;[exact hp|exists fc];unfold prefix;cbn in hpc;rewrite hpc;reflexivity.
Qed.
End CachedOpenedComparison.
Print Assumptions CachedOpenedComparison.simulation.
