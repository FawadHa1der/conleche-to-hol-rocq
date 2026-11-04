(** Actual cached lambda eta certificate, including the verified full-grade
    body type check against the opened codomain. All opened query frames
    follow from the input lambda and the normalized opposite Pi type. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreCertificates CoreKnot
  CoreFuelMonotonicity ResultRefinement CertificateRefinement SourceFrame SourceReduction SourceBinder
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedPrimitiveSyntax CachedMajorTypes
  CachedProofIrrelevance CachedStructureCertificates.
Unset Implicit Arguments.
Module CachedEtaCertificate.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition bodyI mode r d body cod A b:CheckCM bool:=
  bindC(CachedPrimitiveSyntax.inst1M body(EFVar d A)0)(fun b1=>
  bindC(CachedCoreCalls.defeq r(S d)b1(EApp b(EFVar d A)))(fun ok=>if ok then
    if verifiedChecks mode then bindC(CachedCoreCalls.infer r(S d)b1)(fun t1=>
      bindC(CachedPrimitiveSyntax.inst1M cod(EFVar d A)0)(fun t2=>CachedCoreCalls.defeq r(S d)t1 t2))
    else retC true else retC false)).
Definition bodyPure mode r env d body cod A b:Result bool:=
  ok<-CoreReduction.defeq r env(S d)(instantiate1 body(EFVar d A)0)(EApp b(EFVar d A));;
  if ok then if verifiedChecks mode then
    t1<-CoreReduction.infer r env(S d)(instantiate1 body(EFVar d A)0);;
    CoreReduction.defeq r env(S d)t1(instantiate1 cod(EFVar d A)0)
    else ret true else ret false.
Definition withI mode r d A body b wtb:CheckCM bool:=match wtb with
  |EForall A2 cod=>bindC(CachedCoreCalls.defeq r d A2 A)(fun ok=>
    if ok then bodyI mode r d body cod A b else retC false)
  |_=>retC false end.
Definition withPure mode r env d A body b wtb:Result bool:=match wtb with
  |EForall A2 cod=>ok<-CoreReduction.defeq r env d A2 A;;
    if ok then bodyPure mode r env d body cod A b else ret false
  |_=>ret false end.
Definition etaI mode r d A body b:CheckCM bool:=if CoreCertificates.ioNeutral b then
  bindC(CachedMajorTypes.typeI r d b)(withI mode r d A body b)else retC false.
Lemma body_refines:forall mode p q,CallsRefine p q ->forall env d body cod A b,
  Refines(bodyPure mode p env d body cod A b)(bodyPure mode q env d body cod A b).
Proof. intros;unfold bodyPure;steps. Qed.
Lemma with_refines:forall mode p q,CallsRefine p q ->forall env d A body b wtb,
  Refines(withPure mode p env d A body b wtb)(withPure mode q env d A body b wtb).
Proof. intros;unfold withPure,bodyPure;steps. Qed.
Lemma reference:forall mode r env d A body b,
  (if CoreCertificates.ioNeutral b then
    bind(CachedMajorTypes.typePure r env d b)(withPure mode r env d A body b)else ret false)=
    CoreCertificates.etaCert mode r env d A body b.
Proof.
  intros;unfold CoreCertificates.etaCert,CachedMajorTypes.typePure.
  destruct(CoreCertificates.ioNeutral b);[|reflexivity].
  rewrite CachedProofIrrelevance.bind_assoc;apply CachedStructureCertificates.bind_congr;intro tb.
  apply CachedStructureCertificates.bind_congr;intro wtb;destruct wtb;reflexivity.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma body_simulation:forall s d body cod A b v out,CSOK mode env s ->
  Frame(S d)(instantiate1 body(EFVar d A)0) ->Frame(S d)(EApp b(EFVar d A)) ->
  Frame(S d)(instantiate1 cod(EFVar d A)0) ->bodyI mode r d body cod A b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,bodyPure mode(CoreKnot.pureKnot mode fuel)env d body cod A b=ret v.
Proof.
  intros s d body cod A b v out hs hbody hb hcod hr;unfold bodyI,bindC in hr.
  rewrite CachedPrimitiveSyntax.inst1_wrapper in hr;cbn[bind ret fst snd]in hr.
  apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.comparison mode env r calls s(S d)_ _ hs hbody hb ok post hc)as[hp[fc hpc]].
  destruct ok.
  - destruct(verifiedChecks mode)eqn:hv.
    + apply bind_ok in hr as[[t1 post2][hi hr]];cbn[fst snd]in hr.
      destruct(CachedFramedCalls.inference mode env r calls post(S d)_ hp hbody t1 post2 hi)as[hp2[ht1[fi hpi]]].
      rewrite CachedPrimitiveSyntax.inst1_wrapper in hr;cbn[bind ret fst snd]in hr.
      destruct(CachedFramedCalls.comparison mode env r calls post2(S d)_ _ hp2 ht1 hcod v out hr)as[ho[fe hpe]].
      split;[exact ho|exists(Nat.max fc(Nat.max fi fe))];unfold bodyPure.
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc(Nat.max fi fe))ltac:(lia)mode)env(S d)_ _ true hpc);cbn[bind ret];rewrite hv.
      rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fc(Nat.max fi fe))ltac:(lia)mode)env(S d)_ t1 hpi);cbn[bind ret].
      exact(equal_refines _ _(CoreFuelMonotonicity.all_slots fe(Nat.max fc(Nat.max fi fe))ltac:(lia)mode)env(S d)_ _ v hpe).
    + inversion hr;subst;split;[exact hp|exists fc];unfold bodyPure;cbn in hpc;rewrite hpc;cbn[bind ret];rewrite hv;reflexivity.
  - inversion hr;subst;split;[exact hp|exists fc];unfold bodyPure;cbn in hpc;rewrite hpc;reflexivity.
Qed.
Lemma with_simulation:forall s d A body b wtb v out,CSOK mode env s ->
  Frame d(ELam A body) ->Frame d b ->Frame d wtb ->withI mode r d A body b wtb s=ret(v,out) ->
  CSOK mode env out /\exists fuel,withPure mode(CoreKnot.pureKnot mode fuel)env d A body b wtb=ret v.
Proof.
  intros s d A body b wtb v out hs hl hb ht hr;unfold withI in hr;unfold withPure.
  destruct wtb;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  apply SourceReduction.frame_lam in hl as[ha[hwbody[hbbody hlbody]]].
  apply SourceReduction.frame_pi in ht as[ha2[hwcod[hbcod hlcod]]].
  unfold bindC in hr;apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.comparison mode env r calls s d _ _ hs ha2 ha ok post hc)as[hp[fc hpc]].
  destruct ok.
  - assert(hbody:Frame(S d)(instantiate1 body(EFVar d A)0))by(apply frame_open;assumption).
    assert(hcod:Frame(S d)(instantiate1 wtb2(EFVar d A)0))by(apply frame_open;assumption).
    assert(hbapp:Frame(S d)(EApp b(EFVar d A)))by(apply SourceReduction.frame_app;split;
      [apply SourceBinder.frame_weaken;exact hb|apply SourceBinder.frame_new;exact ha]).
    destruct(body_simulation post d body wtb2 A b v out hp hbody hbapp hcod hr)as[ho[fb hpb]].
    split;[exact ho|exists(Nat.max fc fb)].
    rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fb)(Nat.le_max_l fc fb)mode)env d _ _ true hpc);cbn[bind ret].
    exact(body_refines mode _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fc fb)(Nat.le_max_r fc fb)mode)env d body wtb2 A b v hpb).
  - inversion hr;subst;split;[exact hp|exists fc];cbn in hpc;rewrite hpc;reflexivity.
Qed.
Theorem simulation:forall s d A body b v out,CSOK mode env s ->Frame d(ELam A body) ->Frame d b ->
  etaI mode r d A body b s=ret(v,out) ->CSOK mode env out /\exists fuel,
  CoreCertificates.etaCert mode(CoreKnot.pureKnot mode fuel)env d A body b=ret v.
Proof.
  intros s d A body b v out hs hl hb hr;unfold etaI in hr.
  destruct(CoreCertificates.ioNeutral b)eqn:hn.
  - unfold bindC in hr;apply bind_ok in hr as[[wtb post][ht hr]];cbn[fst snd]in hr.
    destruct(CachedMajorTypes.simulation mode env r calls s d b wtb post hs hb ht)as[hp[hft[ft hpt]]].
    destruct(with_simulation post d A body b wtb v out hp hl hb hft hr)as[ho[fb hpb]].
    split;[exact ho|exists(Nat.max ft fb)];rewrite <-reference,hn.
    rewrite(CachedMajorTypes.monotone ft(Nat.max ft fb)(Nat.le_max_l ft fb)mode env d b wtb hpt);cbn[bind ret].
    exact(with_refines mode _ _(CoreFuelMonotonicity.all_slots fb(Nat.max ft fb)(Nat.le_max_r ft fb)mode)env d A body b wtb v hpb).
  - inversion hr;subst;split;[exact hs|exists 0];unfold CoreCertificates.etaCert;rewrite hn;reflexivity.
Qed.
End Simulation.
End CachedEtaCertificate.
Print Assumptions CachedEtaCertificate.simulation.
