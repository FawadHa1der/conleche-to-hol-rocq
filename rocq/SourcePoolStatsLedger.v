(** Pointwise statistics/debt ledger. The gate determines whether a
    worker may publish a task payload, is awaiting its heartbeat, or failed.
    This records full statistics rather than only their record counts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolStatsDelay SourceStats ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolStatsLedger.
Module M:=SourcePoolMonitoredTasks.
Module D:=SourcePoolStatsDelay.
Module S:=SourceStats.
Definition Gate phase gate:=match gate with
 |M.Ready|M.BeginStart _ _|M.BeginCurrent _=>phase=D.Clean
 |M.Failed error=>exists k ts te,phase=D.Aborted error k ts te
 |_=>exists k ts te,phase=D.Owed k ts te end.
Definition Rel stats gate debt:=D.Good debt /\ D.early debt=stats /\ Gate(D.phase debt)gate.
Inductive Aligned:list S.WStats->list M.Gate->list D.State->Prop:=
 |nil:Aligned[][][]
 |cons:forall stats gate debt ss gs ds,Rel stats gate debt->Aligned ss gs ds->Aligned(stats::ss)(gate::gs)(debt::ds).
Theorem initial count:Aligned(repeat S.empty count)(repeat M.Ready count)(repeat D.initial count).
Proof. induction count;cbn[repeat];constructor;[repeat split;reflexivity|exact IHcount]. Qed.
Lemma at_gate stats gates debts:Aligned stats gates debts->forall w gate,nth_error gates w=Some gate->
 exists st debt,nth_error stats w=Some st /\ nth_error debts w=Some debt /\ Rel st gate debt.
Proof.
 intro All;induction All;intros[|w]value Get;try discriminate;cbn[nth_error]in Get|-*.
 - injection Get;intro Equal;subst value;exists stats,debt;split;[reflexivity|split;[reflexivity|exact H]].
 - exact(IHAll w value Get).
Qed.
Lemma replace stats gates debts:Aligned stats gates debts->forall w st gate debt,Rel st gate debt->
 Aligned(ExportRoundsSet.set S.WStats stats w st)(ExportRoundsSet.set M.Gate gates w gate)(ExportRoundsSet.set D.State debts w debt).
Proof.
 intro All;induction All;intros[|w]st g d Good;cbn[ExportRoundsSet.set];constructor;auto.
Qed.
Lemma set_same A(xs:list A):forall w value,nth_error xs w=Some value->ExportRoundsSet.set A xs w value=xs.
Proof.
 induction xs;intros[|w]value Get;try discriminate;cbn[nth_error]in Get;cbn[ExportRoundsSet.set];[injection Get;intro;subst;reflexivity|f_equal;apply IHxs;exact Get].
Qed.
Theorem gate_change stats gates debts w old next:Aligned stats gates debts->nth_error gates w=Some old->
 (forall phase,Gate phase old->Gate phase next)->Aligned stats(ExportRoundsSet.set M.Gate gates w next)debts.
Proof.
 intros All Get Keep;destruct(at_gate _ _ _ All w old Get)as[st[debt[St[Debt[Valid[Early Phase]]]]]].
 pose proof(replace _ _ _ All w st next debt(conj Valid(conj Early(Keep _ Phase))))as New.
 rewrite(set_same _ _ _ _ St),(set_same _ _ _ _ Debt)in New;exact New.
Qed.
Definition Slot w action before after:=exists old next,nth_error before w=Some old /\
 D.step action old=Some next /\ after=ExportRoundsSet.set D.State before w next.
Theorem account stats gates debts w old k ts te next:Aligned stats gates debts->
 nth_error gates w=Some M.Ready->nth_error stats w=Some old->
 Gate(D.Owed k ts te)next->exists after,Slot w(D.Account k ts te)debts after /\
 Aligned(ExportRoundsSet.set S.WStats stats w(S.add old k ts te))(ExportRoundsSet.set M.Gate gates w next)after.
Proof.
 intros All Get St NewGate;destruct(at_gate _ _ _ All w M.Ready Get)as[st[debt[St0[Debt[Valid[Early Phase]]]]]].
 assert(EarlyOld:D.early debt=old)by congruence;cbn[Gate]in Phase.
 set(nextDebt:=D.mkState(S.add(D.early debt)k ts te)(D.committed debt)(D.Owed k ts te)).
 assert(Step:D.step(D.Account k ts te)debt=Some nextDebt)by(unfold D.step;rewrite Phase;reflexivity).
 exists(ExportRoundsSet.set D.State debts w nextDebt);split.
 - exists debt,nextDebt;repeat split;assumption||reflexivity.
 - apply replace;[exact All|split;[exact(D.step_good _ _ _ Valid Step)|split;[cbn[nextDebt D.early];rewrite EarlyOld;reflexivity|exact NewGate]]].
Qed.
Theorem immediate stats gates debts w old k ts te:Aligned stats gates debts->
 nth_error gates w=Some M.Ready->nth_error stats w=Some old->
 exists after,Slot w(D.Immediate k ts te)debts after /\ Aligned(ExportRoundsSet.set S.WStats stats w(S.add old k ts te))gates after.
Proof.
 intros All Get St;destruct(at_gate _ _ _ All w M.Ready Get)as[st[debt[St0[Debt[Valid[Early Phase]]]]]].
 assert(EarlyOld:D.early debt=old)by congruence;cbn[Gate]in Phase.
 set(nextDebt:=D.mkState(S.add(D.early debt)k ts te)(S.add(D.committed debt)k ts te)D.Clean).
 assert(Step:D.step(D.Immediate k ts te)debt=Some nextDebt)by(unfold D.step;rewrite Phase;reflexivity).
 exists(ExportRoundsSet.set D.State debts w nextDebt);split.
 - exists debt,nextDebt;repeat split;assumption||reflexivity.
 - rewrite <-(set_same _ _ _ _ Get);apply replace;[exact All|].
   split;[exact(D.step_good _ _ _ Valid Step)|split;[cbn[nextDebt D.early];rewrite EarlyOld;reflexivity|reflexivity]].
Qed.
Definition cleanup_action error:=match error with None=>D.Complete|Some error=>D.Fail error end.
Definition cleanup_gate error:=match error with None=>M.Ready|Some error=>M.Failed error end.
Theorem cleanup stats gates debts w error:Aligned stats gates debts->nth_error gates w=Some(M.Unlock error)->
 exists after,Slot w(cleanup_action error)debts after /\ Aligned stats(ExportRoundsSet.set M.Gate gates w(cleanup_gate error))after.
Proof.
 intros All Get;destruct(at_gate _ _ _ All w(M.Unlock error)Get)as[st[debt[St[Debt[Valid[Early Phase]]]]]].
 destruct Phase as[k[ts[te Phase]]].
 destruct error as[error|];cbn[cleanup_action cleanup_gate].
 - set(next:=D.mkState(D.early debt)(D.committed debt)(D.Aborted error k ts te)).
   assert(Step:D.step(D.Fail error)debt=Some next)by(unfold D.step;rewrite Phase;reflexivity).
   exists(ExportRoundsSet.set D.State debts w next);split.
   + exists debt,next;repeat split;assumption||reflexivity.
   + rewrite <-(set_same _ _ _ _ St);apply replace;[exact All|split;[exact(D.step_good _ _ _ Valid Step)|split;[exact Early|exists k,ts,te;reflexivity]]].
 - set(next:=D.mkState(D.early debt)(S.add(D.committed debt)k ts te)D.Clean).
   assert(Step:D.step D.Complete debt=Some next)by(unfold D.step;rewrite Phase;reflexivity).
   exists(ExportRoundsSet.set D.State debts w next);split.
   + exists debt,next;repeat split;assumption||reflexivity.
   + rewrite <-(set_same _ _ _ _ St);apply replace;[exact All|split;[exact(D.step_good _ _ _ Valid Step)|split;[exact Early|reflexivity]]].
Qed.
Theorem returned stats gates debts w st debt:Aligned stats gates debts->nth_error gates w=Some M.Ready->
 nth_error stats w=Some st->nth_error debts w=Some debt->D.receipt debt=Some(inr st).
Proof.
 intros All Get St Debt;destruct(at_gate _ _ _ All w M.Ready Get)as[st0[debt0[St0[Debt0[Valid[Early Phase]]]]]].
 assert(Receipt:D.receipt debt0=Some(inr st0)).
 {rewrite D.receipt_exact by exact Valid;unfold D.shadow_receipt;rewrite Phase,Early;reflexivity. }
 congruence.
Qed.
End SourcePoolStatsLedger.
Print Assumptions SourcePoolStatsLedger.account.
Print Assumptions SourcePoolStatsLedger.cleanup.
Print Assumptions SourcePoolStatsLedger.returned.
