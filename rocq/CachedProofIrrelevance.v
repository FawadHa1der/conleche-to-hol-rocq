(** The actual two-stage proof-irrelevance query: IO inference twice, then
    normalization and a cached universe comparison. A false comparison on
    the first side still executes the second side, matching the source. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockInstall MajorPreparation CoreReduction
  CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame CachedState CachedInvariant
  CachedLevels CachedSyntaxEffects CachedCoreCalls CachedFramedCalls.
Import ListNotations.
Unset Implicit Arguments.
Module CachedProofIrrelevance.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition typeSortI r d a:CheckCM Expr:=
  bindC(CachedCoreCalls.inferIO r d a)(fun ta=>
  bindC(CachedCoreCalls.inferIO r d ta)(fun tta=>CachedCoreCalls.whnf r d tta)).
Definition typeSort r env d a:Result Expr:=
  ta<-CoreReduction.inferIO r env d a;;tta<-CoreReduction.inferIO r env d ta;;CoreReduction.whnf r env d tta.
Definition levelZeroI u:CheckCM bool:=bindC(CachedLevels.isEquivLM u LZero)(fun o=>
  fun s=>b<-liftFueled UniverseMismatch o;;ret(b,s)).
Definition proofIrrelI r d a b:CheckCM bool:=bindC(typeSortI r d a)(fun sa=>match sa with
  |ESort u=>bindC(levelZeroI u)(fun okA=>bindC(typeSortI r d b)(fun sb=>match sb with
    |ESort v=>bindC(levelZeroI v)(fun okB=>retC(okA&&okB))|_=>retC false end))
  |_=>retC false end).
Definition proofIrrel r env d a b:Result bool:=sa<-typeSort r env d a;;match sa with
  |ESort u=>okA<-liftFueled UniverseMismatch(UniverseCompare.isEquiv u LZero);;
    sb<-typeSort r env d b;;match sb with
    |ESort v=>okB<-liftFueled UniverseMismatch(UniverseCompare.isEquiv v LZero);;ret(okA&&okB)
    |_=>ret false end|_=>ret false end.
Lemma bind_assoc:forall A B C(p:Result A)(f:A->Result B)(g:B->Result C),
  bind(bind p f)g=bind p(fun a=>bind(f a)g).
Proof. intros A B C[p|err]f g;reflexivity. Qed.
Lemma proof_reference:forall r env d a b,proofIrrel r env d a b=
  MajorPreparation.proofIrrel(CoreReduction.majorCalls r)env d a b.
Proof.
  intros;unfold proofIrrel,typeSort,MajorPreparation.proofIrrel;
    cbn[CoreReduction.majorCalls MajorPreparation.inferOnly MajorPreparation.fullOps CoreReduction.checkerOps opWhnf].
  destruct(CoreReduction.inferIO r env d a)as[err|ta];cbn[bind];try reflexivity.
  destruct(CoreReduction.inferIO r env d ta)as[err|tta];cbn[bind];try reflexivity.
  destruct(CoreReduction.whnf r env d tta)as[err|sa];cbn[bind];try reflexivity.
  destruct sa;try reflexivity.
  destruct(liftFueled UniverseMismatch(UniverseCompare.isEquiv l LZero))as[err|okA];cbn[bind];try reflexivity.
  destruct(CoreReduction.inferIO r env d b)as[err|tb];cbn[bind];try reflexivity.
  destruct(CoreReduction.inferIO r env d tb)as[err|ttb];cbn[bind];try reflexivity.
Qed.
Lemma typeSort_mono:forall f F, f<=F ->forall mode env d a v,
  typeSort(CoreKnot.pureKnot mode f)env d a=ret v ->
  typeSort(CoreKnot.pureKnot mode F)env d a=ret v.
Proof. intros f F h mode env d a;apply (fun h=>h);unfold typeSort;pose proof(CoreFuelMonotonicity.all_slots f F h mode);steps. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem typeSort_simulation:forall s d a v out,CSOK mode env s ->Frame d a ->
  typeSortI r d a s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
  typeSort(CoreKnot.pureKnot mode fuel)env d a=ret v.
Proof.
  intros s d a v out hs ha hr;unfold typeSortI,bindC in hr.
  apply bind_ok in hr as[[ta s1][h1 hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.inferenceIO mode env r calls s d a hs ha ta s1 h1)as[hs1[hfa[f1 hp1]]].
  apply bind_ok in hr as[[tta s2][h2 hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.inferenceIO mode env r calls s1 d ta hs1 hfa tta s2 h2)as[hs2[hfta[f2 hp2]]].
  destruct(CachedFramedCalls.normal mode env r calls s2 d tta hs2 hfta v out hr)as[ho[hfv[f3 hp3]]].
  split;[exact ho|split;[exact hfv|exists(Nat.max f1(Nat.max f2 f3))]].
  unfold typeSort.
  rewrite(io_refines _ _(CoreFuelMonotonicity.all_slots f1(Nat.max f1(Nat.max f2 f3))ltac:(lia)mode)env d a ta hp1);cbn[bind ret].
  rewrite(io_refines _ _(CoreFuelMonotonicity.all_slots f2(Nat.max f1(Nat.max f2 f3))ltac:(lia)mode)env d ta tta hp2);cbn[bind ret].
  exact(normal_refines _ _(CoreFuelMonotonicity.all_slots f3(Nat.max f1(Nat.max f2 f3))ltac:(lia)mode)env d tta v hp3).
Qed.
Theorem level_simulation:forall s u b out,CSOK mode env s ->levelZeroI u s=ret(b,out) ->
  CSOK mode env out /\liftFueled UniverseMismatch(UniverseCompare.isEquiv u LZero)=ret b.
Proof.
  intros s u b out hs hr;unfold levelZeroI,bindC in hr.
  apply bind_ok in hr as[[o post][he hr]];cbn[fst snd]in hr.
  destruct(CachedSyntaxEffects.equivalence mode env s u LZero o post hs he)as[hp ho];subst o.
  apply bind_ok in hr as[v[hv hr]];inversion hr;subst;auto.
Qed.
Theorem simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->
  proofIrrelI r d a b s=ret(v,out) ->CSOK mode env out /\exists fuel,
  MajorPreparation.proofIrrel(CoreReduction.majorCalls(CoreKnot.pureKnot mode fuel))env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold proofIrrelI,bindC in hr.
  apply bind_ok in hr as[[sa s1][h1 hr]];cbn[fst snd]in hr.
  destruct(typeSort_simulation s d a sa s1 hs ha h1)as[hs1[hsa[fa hpa]]].
  destruct sa;try(inversion hr;subst;split;[exact hs1|exists fa;rewrite <-proof_reference;unfold proofIrrel;rewrite hpa;reflexivity]).
  apply bind_ok in hr as[[okA s2][h2 hr]];cbn[fst snd]in hr.
  destruct(level_simulation s1 l okA s2 hs1 h2)as[hs2 hla].
  apply bind_ok in hr as[[sb s3][h3 hr]];cbn[fst snd]in hr.
  destruct(typeSort_simulation s2 d b sb s3 hs2 hb h3)as[hs3[hsb[fb hpb]]].
  pose proof(typeSort_mono fa(Nat.max fa fb)(Nat.le_max_l fa fb)mode env d a(ESort l)hpa)as hpa'.
  pose proof(typeSort_mono fb(Nat.max fa fb)(Nat.le_max_r fa fb)mode env d b sb hpb)as hpb'.
  destruct sb;try(inversion hr;subst;split;[exact hs3|exists(Nat.max fa fb);rewrite <-proof_reference;
    unfold proofIrrel;rewrite hpa';cbn[bind ret];rewrite hla;cbn[bind ret];rewrite hpb';reflexivity]).
  apply bind_ok in hr as[[okB s4][h4 hr]];cbn[fst snd]in hr.
  destruct(level_simulation s3 l0 okB s4 hs3 h4)as[hs4 hlb].
  inversion hr;subst;split;[exact hs4|exists(Nat.max fa fb);rewrite <-proof_reference].
  unfold proofIrrel;rewrite hpa';cbn[bind ret];rewrite hla;cbn[bind ret];rewrite hpb';cbn[bind ret];rewrite hlb;reflexivity.
Qed.
End Simulation.
End CachedProofIrrelevance.

Print Assumptions CachedProofIrrelevance.simulation.
