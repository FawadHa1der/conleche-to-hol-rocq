(** Exact cached lazy-delta step, including projection priority, reducibility
    hints and the guarded reversed-spine shortcut. Continuation operands
    retain their source frames for the subsequent self-tail loop. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreDefEq CoreKnot
  ResultRefinement EqualityRefinement CoreFuelMonotonicity SourceFrame SourceScopes CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedGuards CachedEqualityBasics CachedDeltaBranches.
Unset Implicit Arguments.
Module CachedDeltaStep.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement CoreDefEq CachedDeltaBranches.
Definition stepI mode r fe d a b:CheckCM DeltaStep:=
  match CachedGuards.unfoldableHeadC fe a,CachedGuards.unfoldableHeadC fe b with
  |false,false=>retC Unknown
  |true,false=>bindC(CachedEqualityBasics.tryUnfoldProjAppI r d b)(fun o=>match o with
    |Some b2=>quickI mode r d a b2|None=>leftI mode r fe d a b end)
  |false,true=>bindC(CachedEqualityBasics.tryUnfoldProjAppI r d a)(fun o=>match o with
    |Some a2=>quickI mode r d a2 b|None=>rightI mode r fe d a b end)
  |true,true=>let ha:=CachedGuards.headHintC fe a in let hb:=CachedGuards.headHintC fe b in
    if hintLt hb ha then leftI mode r fe d a b else
    if hintLt ha hb then rightI mode r fe d a b else
    bindC(if sameRegular ha hb&&CachedGuards.sameConstHeadsC a b then CachedEqualityBasics.defeqSpineI r d a b else retC false)(fun same=>
      if same then retC Eq else bothI mode r fe d a b)end.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Theorem simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->stepI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\Framed d v /\exists fuel,lazyDeltaStep mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold stepI in hr;unfold lazyDeltaStep.
  destruct(CachedGuards.heads_correspond fe env lookup a)as[_[hha[hua _]]].
  destruct(CachedGuards.heads_correspond fe env lookup b)as[_[hhb[hub _]]].
  rewrite hha,hhb,hua,hub in hr.
  assert(hsame:CachedGuards.sameConstHeadsC a b=CoreReduction.sameConstHeads a b)by reflexivity.
  rewrite hsame in hr.
  destruct(CoreReduction.unfoldableHead env a);destruct(CoreReduction.unfoldableHead env b).
  - destruct(hintLt(CoreReduction.headHint env b)(CoreReduction.headHint env a));
      [eapply left_simulation;[exact lookup|exact calls|exact scopes|exact hs|exact ha|exact hb|exact hr]|].
    destruct(hintLt(CoreReduction.headHint env a)(CoreReduction.headHint env b));
      [eapply right_simulation;[exact lookup|exact calls|exact scopes|exact hs|exact ha|exact hb|exact hr]|].
    unfold bindC in hr;apply bind_ok in hr as[[same post][hc hr]];cbn[fst snd]in hr.
    assert(hsp:CSOK mode env post /\exists fuel,
      (if sameRegular(CoreReduction.headHint env a)(CoreReduction.headHint env b)&&CoreReduction.sameConstHeads a b then
        defeqSpine(CoreKnot.pureKnot mode fuel)env d a b else ret false)=ret same).
    { destruct(sameRegular(CoreReduction.headHint env a)(CoreReduction.headHint env b)&&CoreReduction.sameConstHeads a b).
      - eapply CachedEqualityBasics.spine;[exact calls|exact hs|exact ha|exact hb|exact hc].
      - inversion hc;subst;split;[exact hs|exists 0;reflexivity]. }
    destruct hsp as[hp[fc hpc]];destruct same.
    + inversion hr;subst;split;[exact hp|split;[exact I|exists fc;rewrite hpc;reflexivity]].
    + destruct(both_simulation mode env fe r lookup calls scopes post d a b v out hp ha hb hr)as[ho[hfv[fb hpb]]].
      split;[exact ho|split;[exact hfv|exists(Nat.max fc fb)]].
      assert(hpc':(if sameRegular(CoreReduction.headHint env a)(CoreReduction.headHint env b)&&CoreReduction.sameConstHeads a b then
        defeqSpine(CoreKnot.pureKnot mode(Nat.max fc fb))env d a b else ret false)=ret false).
      { destruct(sameRegular(CoreReduction.headHint env a)(CoreReduction.headHint env b)&&CoreReduction.sameConstHeads a b);[|exact hpc].
        exact(EqualityRefinement.spine _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fb)(Nat.le_max_l fc fb)mode)env d a b false hpc). }
      rewrite hpc';cbn[bind ret].
      exact(EqualityRefinement.delta_both _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fc fb)(Nat.le_max_r fc fb)mode)mode env d a b v hpb).
  - unfold bindC in hr;apply bind_ok in hr as[[ob post][hc hr]];cbn[fst snd]in hr.
    destruct(CachedEqualityBasics.projection mode env r calls s d b ob post hs hb hc)as[hp[hfo[fc hpc]]].
    destruct ob as[b2|].
    + destruct(quick_simulation mode env r calls post d a b2 v out hp ha hfo hr)as[ho[hfv[fq hpq]]].
      split;[exact ho|split;[exact hfv|exists(Nat.max fc fq)]].
      rewrite(EqualityRefinement.unfold_projection _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fq)(Nat.le_max_l fc fq)mode)env d b(Some b2)hpc);cbn[bind ret].
      exact(EqualityRefinement.delta_quick _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fc fq)(Nat.le_max_r fc fq)mode)mode env d a b2 v hpq).
    + destruct(left_simulation mode env fe r lookup calls scopes post d a b v out hp ha hb hr)as[ho[hfv[fb hpb]]].
      split;[exact ho|split;[exact hfv|exists(Nat.max fc fb)]].
      rewrite(EqualityRefinement.unfold_projection _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fb)(Nat.le_max_l fc fb)mode)env d b None hpc);cbn[bind ret].
      exact(EqualityRefinement.delta_left _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fc fb)(Nat.le_max_r fc fb)mode)mode env d a b v hpb).
  - unfold bindC in hr;apply bind_ok in hr as[[oa post][hc hr]];cbn[fst snd]in hr.
    destruct(CachedEqualityBasics.projection mode env r calls s d a oa post hs ha hc)as[hp[hfo[fc hpc]]].
    destruct oa as[a2|].
    + destruct(quick_simulation mode env r calls post d a2 b v out hp hfo hb hr)as[ho[hfv[fq hpq]]].
      split;[exact ho|split;[exact hfv|exists(Nat.max fc fq)]].
      rewrite(EqualityRefinement.unfold_projection _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fq)(Nat.le_max_l fc fq)mode)env d a(Some a2)hpc);cbn[bind ret].
      exact(EqualityRefinement.delta_quick _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fc fq)(Nat.le_max_r fc fq)mode)mode env d a2 b v hpq).
    + destruct(right_simulation mode env fe r lookup calls scopes post d a b v out hp ha hb hr)as[ho[hfv[fb hpb]]].
      split;[exact ho|split;[exact hfv|exists(Nat.max fc fb)]].
      rewrite(EqualityRefinement.unfold_projection _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fb)(Nat.le_max_l fc fb)mode)env d a None hpc);cbn[bind ret].
      exact(EqualityRefinement.delta_right _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fc fb)(Nat.le_max_r fc fb)mode)mode env d a b v hpb).
  - inversion hr;subst;split;[exact hs|split;[exact I|exists 0;reflexivity]].
Qed.
End Simulation.
End CachedDeltaStep.
Print Assumptions CachedDeltaStep.simulation.
