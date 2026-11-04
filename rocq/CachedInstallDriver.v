(** Source Installed.lean phase A and the two-phase fold. The immediate
    declaration checker is an explicit implementation parameter while its
    cached inductive/native stages are connected separately. Separable
    records, source guards, pushes, pending counters, fresh states and the
    ordered phase-B execution are fully concrete here. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceIndex SourcePins SourceTrustStage SourceCheckerSplit
  CachedState CachedDeclarationChecks CachedIndexedValues CachedPending.
Import ListNotations.
Unset Implicit Arguments.
Module CachedInstallDriver.
Import BlockInstallation CachedState.
Definition Immediate:=SourceIndex.Indexed->Declaration->CheckCM SourceIndex.Indexed.
Definition valueGuards fe cv val:CheckCM unit:=bindC flushC(fun _=>
  bindC(CachedDeclarationChecks.lift(CachedIndexedValues.header fe cv))(fun _=>
    CachedDeclarationChecks.lift(CachedIndexedValues.valueGuards fe cv val))).
Definition pending kind cv val i fe:=CachedPending.mkPending(SourceCheckerSplit.mkValueGroup kind cv val)i(SourceIndex.visibleBelow fe).
Definition keep(immediate:Immediate)fe(pend:list CachedPending.Pending)d:=bindC(immediate fe d)(fun next=>retC(next,pend)).
Definition step(immediate:Immediate)i fe pend(d:Declaration):CheckCM(SourceIndex.Indexed*list CachedPending.Pending):=
  match d with
  |DeclDefn cv val hint=>if Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames then
      keep immediate fe pend d else
      bindC(valueGuards fe cv val)(fun _=>retC(SourceIndex.push fe(CIDefn cv val hint),
        pend++[pending SourceCheckerSplit.DefinitionValue cv val i fe]))
  |DeclThm cv val=>bindC flushC(fun _=>bindC(CachedDeclarationChecks.lift(CachedIndexedValues.header fe cv))(fun _=>
      retC(SourceIndex.push fe(CIThm cv),pend++[pending SourceCheckerSplit.TheoremValue cv val i fe])))
  |DeclOpaque cv val=>if Name_mem(cv_name cv)SourceTrustStage.reduceOpNames then keep immediate fe pend d else
      bindC(valueGuards fe cv val)(fun _=>retC(SourceIndex.push fe(CIAxiom cv),
        pend++[pending SourceCheckerSplit.OpaqueValue cv val i fe]))
  |_=>keep immediate fe pend d end.
Record Accumulator:=mkAccumulator{position:nat;environment:SourceIndex.Indexed;pendingChecks:list CachedPending.Pending}.
Definition declStep immediate(p:Accumulator)d:CachedPending.Result Accumulator:=
  if SourcePins.andPinOk d then
    match step immediate(position p)(environment p)(pendingChecks p)d empty with
    |inl e=>inl(CachedPending.CheckFailure e(position p))
    |inr((fe,pend),_)=>inr(mkAccumulator(S(position p))fe pend)end
  else inl(CachedPending.AndPinFailure(position p)).
Fixpoint install immediate ds p:CachedPending.Result Accumulator:=match ds with
  |[]=>inr p|d::rest=>match declStep immediate p d with inl e=>inl e|inr next=>install immediate rest next end end.
Definition initial:=mkAccumulator 0(SourceIndex.make Env_empty)[].
Definition checkDecls immediate mode ds:CachedPending.Result Env:=match install immediate ds initial with
  |inl e=>inl e|inr p=>match CachedPending.walk mode(environment p)(pendingChecks p)with
    |inl e=>inl e|inr _=>inr(SourceIndex.environment(environment p))end end.
Inductive Run immediate:list Declaration->Accumulator->Accumulator->Prop:=
  |run_nil:forall p,Run immediate[]p p
  |run_cons:forall d ds p next out,declStep immediate p d=inr next->Run immediate ds next out->Run immediate(d::ds)p out.
Theorem run_fold:forall immediate ds p out,Run immediate ds p out<->install immediate ds p=inr out.
Proof.
  intros immediate ds;induction ds as[|d ds ih];intros p out;split.
  - intro h;inversion h;reflexivity.
  - intro h;inversion h;constructor.
  - intro h;inversion h as[|d0 ds0 p0 next out0 hs rest];subst;cbn[install];rewrite hs;apply ih;assumption.
  - cbn[install];destruct(declStep immediate p d)as[e|next]eqn:hs;[discriminate|].
    intro h;apply run_cons with(next:=next);[exact hs|apply ih;exact h].
Qed.
Theorem and_first:forall immediate p d,SourcePins.andPinOk d=false->declStep immediate p d=inl(CachedPending.AndPinFailure(position p)).
Proof. intros;unfold declStep;rewrite H;reflexivity. Qed.
Theorem step_position:forall immediate p d out,declStep immediate p d=inr out->position out=S(position p).
Proof.
  intros immediate p d out h;unfold declStep in h;destruct(SourcePins.andPinOk d);[|discriminate].
  destruct(step immediate(position p)(environment p)(pendingChecks p)d empty)as[e|[[fe pend]s]];[discriminate|inversion h;reflexivity].
Qed.
Theorem fold_position:forall ds immediate p out,install immediate ds p=inr out->position out=position p+length ds.
Proof.
  induction ds as[|d ds ih];intros immediate p out h;[inversion h;cbn[length];lia|].
  cbn[install]in h;destruct(declStep immediate p d)as[e|next]eqn:hs;[discriminate|].
  pose proof(ih immediate next out h)as hp;pose proof(step_position immediate p d next hs)as hn;cbn[length];lia.
Qed.
Theorem theorem_installs_by_statement:forall immediate i fe pend cv val s,
  CachedIndexedValues.header fe cv=ret tt->
  step immediate i fe pend(DeclThm cv val)s=ret((SourceIndex.push fe(CIThm cv),
    pend++[pending SourceCheckerSplit.TheoremValue cv val i fe]),flushed s).
Proof. intros;cbn[step bindC flushC];unfold CachedDeclarationChecks.lift;rewrite H;reflexivity. Qed.
Theorem visibility_before_push:forall kind cv val i fe,
  CachedPending.visibility(pending kind cv val i fe)=SourceIndex.visibleBelow fe /\
  CachedPending.position(pending kind cv val i fe)=i.
Proof. intros;split;reflexivity. Qed.
Theorem accepts:forall immediate mode ds env,checkDecls immediate mode ds=inr env<->
  exists p,Run immediate ds initial p /\
    Forall(fun pc=>exists out,CachedPending.check mode(environment p)pc empty=ret(tt,out))(pendingChecks p) /\
    env=SourceIndex.environment(environment p).
Proof.
  intros immediate mode ds env;unfold checkDecls;split.
  - destruct(install immediate ds initial)as[e|p]eqn:hi;[discriminate|].
    destruct(CachedPending.walk mode(environment p)(pendingChecks p))as[e|[]]eqn:hc;[discriminate|].
    intro h;inversion h;exists p;split;[apply run_fold;exact hi|split;[apply CachedPending.walk_success;exact hc|reflexivity]].
  - intros[p[hi[hc ->]]];apply run_fold in hi;apply CachedPending.walk_success in hc;rewrite hi,hc;reflexivity.
Qed.
End CachedInstallDriver.
Print Assumptions CachedInstallDriver.accepts.
Print Assumptions CachedInstallDriver.theorem_installs_by_statement.
