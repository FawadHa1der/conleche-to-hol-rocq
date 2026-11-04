(** Cached native-Nat comparison arm. The source's shared eager/closed
    guard controls both ordered probes; a successful first probe skips the
    second. The caller supplies only the final delta continuation. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreNative CoreReduction CoreDefEq CoreKnot
  ResultRefinement MajorRefinement CoreFuelMonotonicity SourceFrame CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedNative CachedNormalFrames CachedDeltaBranches.
Unset Implicit Arguments.
Module CachedLazyNative.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement CoreDefEq.
Definition verdict(b:bool):=if b then Eq else Diff.
Definition runI r fe d (fold:bool) a b(next:CheckCM DeltaStep):CheckCM DeltaStep:=
  bindC(if fold then CachedNative.reduceNatI r fe d a else retC None)(fun an=>match an with
  |Some a2=>bindC(CachedCoreCalls.defeq r d a2 b)(fun v=>retC(verdict v))
  |None=>bindC(if fold then CachedNative.reduceNatI r fe d b else retC None)(fun bn=>match bn with
    |Some b2=>bindC(CachedCoreCalls.defeq r d a b2)(fun v=>retC(verdict v))|None=>next end)end).
Definition run r env d (fold:bool) a b(next:Result DeltaStep):Result DeltaStep:=
  an<-(if fold then CoreNative.reduceNat(CoreReduction.checkerOps r)env d a else ret None);;
  match an with
  |Some a2=>v<-CoreReduction.defeq r env d a2 b;;ret(verdict v)
  |None=>bn<-(if fold then CoreNative.reduceNat(CoreReduction.checkerOps r)env d b else ret None);;
    match bn with Some b2=>v<-CoreReduction.defeq r env d a b2;;ret(verdict v)|None=>next end end.
Lemma refines:forall p q,CallsRefine p q ->forall env d fold a b next next',Refines next next' ->
  Refines(run p env d fold a b next)(run q env d fold a b next').
Proof.
  intros;unfold run;destruct fold;cbn[bind ret];[|assumption].
  apply bind_refines;[apply MajorRefinement.native;apply checker_refines;assumption|intro x].
  destruct x;[steps|apply bind_refines;[apply MajorRefinement.native;apply checker_refines;assumption|intro y;destruct y;steps]].
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma probe:forall (fold:bool) s d a v out,CSOK mode env s ->Frame d a ->
  (if fold then CachedNative.reduceNatI r fe d a else retC None)s=ret(v,out) ->
  CSOK mode env out /\(match v with Some t=>Frame d t|None=>True end) /\exists fuel,
    (if fold then CoreNative.reduceNat(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d a else ret None)=ret v.
Proof.
  intros fold s d a v out hs ha hr;destruct fold.
  - destruct(CachedNative.simulation mode env r calls fe lookup s d a v out hs ha hr)as[ho[f hp]].
    split;[exact ho|split;[destruct v;[eapply CachedNormalFrames.native;exact hp|exact I]|exists f;exact hp]].
  - inversion hr;subst;split;[exact hs|split;[exact I|exists 0;reflexivity]].
Qed.
Lemma probe_mono:forall f F,f<=F ->forall (fold:bool) d a v,
  (if fold then CoreNative.reduceNat(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env d a else ret None)=ret v ->
  (if fold then CoreNative.reduceNat(CoreReduction.checkerOps(CoreKnot.pureKnot mode F))env d a else ret None)=ret v.
Proof.
  intros f F h fold d a;destruct fold;[|auto].
  apply MajorRefinement.native;apply checker_refines;apply CoreFuelMonotonicity.all_slots;exact h.
Qed.
Theorem simulation:forall d fold a b next(nextPure:nat->Result DeltaStep),
  (forall f F,f<=F ->Refines(nextPure f)(nextPure F)) ->
  (forall s v out,CSOK mode env s ->next s=ret(v,out) ->
    CSOK mode env out /\CachedDeltaBranches.Framed d v /\exists fuel,nextPure fuel=ret v) ->
  forall s v out,CSOK mode env s ->Frame d a ->Frame d b ->runI r fe d fold a b next s=ret(v,out) ->
    CSOK mode env out /\CachedDeltaBranches.Framed d v /\exists fuel,
      run(CoreKnot.pureKnot mode fuel)env d fold a b(nextPure fuel)=ret v.
Proof.
  intros d fold a b next nextPure mono sim s v out hs ha hb hr;unfold runI,bindC in hr.
  apply bind_ok in hr as[[an s1][hn1 hr]];cbn[fst snd]in hr.
  destruct(probe fold s d a an s1 hs ha hn1)as[hs1[hfa[f1 hp1]]];destruct an as[a2|].
  - apply bind_ok in hr as[[answer post][he hr]];cbn[fst snd]in hr;inversion hr;subst.
    destruct(CachedFramedCalls.comparison mode env r calls s1 d a2 b hs1 hfa hb answer out he)as[ho[fc hpc]].
    split;[exact ho|split;[destruct answer;exact I|exists(Nat.max f1 fc)]].
    unfold run;rewrite(probe_mono f1(Nat.max f1 fc)(Nat.le_max_l f1 fc)fold d a(Some a2)hp1);cbn[bind ret].
    rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max f1 fc)(Nat.le_max_r f1 fc)mode)env d a2 b answer hpc);reflexivity.
  - apply bind_ok in hr as[[bn s2][hn2 hr]];cbn[fst snd]in hr.
    destruct(probe fold s1 d b bn s2 hs1 hb hn2)as[hs2[hfb[f2 hp2]]];destruct bn as[b2|].
    + apply bind_ok in hr as[[answer post][he hr]];cbn[fst snd]in hr;inversion hr;subst.
      destruct(CachedFramedCalls.comparison mode env r calls s2 d a b2 hs2 ha hfb answer out he)as[ho[fc hpc]].
      split;[exact ho|split;[destruct answer;exact I|exists(Nat.max f1(Nat.max f2 fc))]].
      unfold run;rewrite(probe_mono f1(Nat.max f1(Nat.max f2 fc))ltac:(lia)fold d a None hp1);cbn[bind ret].
      rewrite(probe_mono f2(Nat.max f1(Nat.max f2 fc))ltac:(lia)fold d b(Some b2)hp2);cbn[bind ret].
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max f1(Nat.max f2 fc))ltac:(lia)mode)env d a b2 answer hpc);reflexivity.
    + destruct(sim s2 v out hs2 hr)as[ho[hfv[fr hpr]]];split;[exact ho|split;[exact hfv|exists(Nat.max f1(Nat.max f2 fr))]].
      unfold run;rewrite(probe_mono f1(Nat.max f1(Nat.max f2 fr))ltac:(lia)fold d a None hp1);cbn[bind ret].
      rewrite(probe_mono f2(Nat.max f1(Nat.max f2 fr))ltac:(lia)fold d b None hp2);cbn[bind ret].
      exact(mono fr(Nat.max f1(Nat.max f2 fr))ltac:(lia)v hpr).
Qed.
End Simulation.
End CachedLazyNative.
Print Assumptions CachedLazyNative.simulation.
