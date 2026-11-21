(** Progress gates retain the unique counter owner and exact completed
    count through clock reads, live reporting, write/flush and cleanup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolProgressCounter ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolGateInvariant.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module C:=SourcePoolProgressCounter.
Definition owner phase:=match phase with C.Unlocked=>None|C.Locked w|C.Counted w _|C.Written w _=>Some w end.
Definition Demand phase w gate:=match gate with
 |M.Now _ n|M.LiveNow _ n _|M.Report _ n _ _ _|M.Put _ n _=>phase=C.Counted w n
 |M.Flush _ n=>phase=C.Written w n
 |M.Unlock _=>exists n,phase=C.Counted w n \/ phase=C.Written w n
 |_=>True end.
Definition Linked gates phase:=forall w gate,nth_error gates w=Some gate->Demand phase w gate.
Definition Good s:=Linked(M.gates s)(C.phase(M.counter s)).
Lemma unaffected before after w j gate:j<>w->(owner before=None \/ owner before=Some w)->
 Demand before j gate->Demand after j gate.
Proof.
 intros Different Owner Need;destruct gate;cbn[Demand]in *;try exact I.
 all:try solve[subst before;cbn[owner]in Owner;destruct Owner;congruence].
 destruct Need as[n[Equal|Equal]];subst before;cbn[owner]in Owner;destruct Owner;congruence.
Qed.
Lemma replace gates before after w gate:Linked gates before->(owner before=None \/ owner before=Some w)->
 Demand after w gate->Linked(ExportRoundsSet.set M.Gate gates w gate)after.
Proof.
 intros Old Owner New j g Get;rewrite ExportRoundsSet.lookup in Get.
 destruct(j=?w)eqn:Same.
 - apply Nat.eqb_eq in Same;subst j;destruct(w<?length gates);inversion Get;subst;exact New.
 - apply Nat.eqb_neq in Same;exact(unaffected before after w j g Same Owner(Old j g Get)).
Qed.
Lemma replace_same gates phase w gate:Linked gates phase->Demand phase w gate->
 Linked(ExportRoundsSet.set M.Gate gates w gate)phase.
Proof.
 intros Old New j g Get;rewrite ExportRoundsSet.lookup in Get;destruct(j=?w)eqn:Same.
 - apply Nat.eqb_eq in Same;subst j;destruct(w<?length gates);inversion Get;subst;exact New.
 - exact(Old j g Get).
Qed.
Lemma acquire w s out event:C.step(C.Acquire w)s=Some(out,event)->C.phase s=C.Unlocked /\ C.phase out=C.Locked w.
Proof. unfold C.step;destruct(C.phase s);intro Run;inversion Run;split;reflexivity. Qed.
Lemma bump w s out worker n:C.step(C.Bump w)s=Some(out,C.Completed worker n)->
 C.phase s=C.Locked w /\ C.phase out=C.Counted w n /\ worker=w.
Proof.
 unfold C.step;destruct(C.phase s);try discriminate;destruct(w=?w0)eqn:Equal;try discriminate.
 apply Nat.eqb_eq in Equal;subst w0;destruct(C.A.run w C.increment(C.cell s))as[[ref value]|];intro Run;inversion Run;repeat split;reflexivity.
Qed.
Lemma write w s out event:C.step(C.Write w)s=Some(out,event)->
 exists n,C.phase s=C.Counted w n /\ C.phase out=C.Written w n.
Proof.
 unfold C.step;destruct(C.phase s);try discriminate;destruct(w=?w0)eqn:Equal;try discriminate.
 apply Nat.eqb_eq in Equal;subst w0;intro Run;inversion Run;exists n;split;reflexivity.
Qed.
Lemma release w s out event:C.step(C.Release w)s=Some(out,event)->owner(C.phase s)=Some w /\ C.phase out=C.Unlocked.
Proof.
 unfold C.step;destruct(C.phase s);try discriminate;destruct(w=?w0)eqn:Equal;try discriminate;
 apply Nat.eqb_eq in Equal;subst w0;intro Run;inversion Run;split;reflexivity.
Qed.
Theorem initial stride count n:Good(M.initial stride count n).
Proof.
 intros w gate Get;cbn[M.initial M.gates]in Get;apply nth_error_In in Get;apply repeat_spec in Get;subst gate;exact I.
Qed.
Theorem step core fe pcs stride t0 action s out events:Good s->
 M.step core fe pcs stride t0 action s=Some(out,events)->Good out.
Proof.
 intros Old Run;unfold Good in Old|-*.
 unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.gates M.counter];try exact Old.
 all:try solve[apply replace_same;[exact Old|exact I]].
 all:try solve[apply replace_same;[exact Old|eapply Old;eassumption]].
 all:match goal with Get:nth_error ?gs ?w=Some ?g|-_=>
   pose proof(Old w g Get)as Owned;cbn[Demand]in Owned end.
 all:try solve[apply replace_same;[exact Old|cbn[Demand];first[exact Owned|eexists;left;exact Owned|eexists;right;exact Owned]]].
 all:try solve[match goal with
   A:C.step(C.Acquire ?w)?counter=Some(?locked,?ev),
   B:C.step(C.Bump ?w)?locked=Some(?counted,C.Completed ?worker ?n)|-_=>
   destruct(acquire w counter locked ev A)as[Before _];
   destruct(bump w locked counted worker n B)as[_[After _]];
   eapply replace;[exact Old|left;rewrite Before;reflexivity|cbn[Demand];first[exact After|exists n;left;exact After]]end].
 all:try solve[match goal with H:C.step(C.Write ?w)?counter=Some(?next,?ev)|-_=>
   destruct(write w counter next ev H)as[n0[Before After]];
   eapply replace;[exact Old|right;rewrite Before;reflexivity|cbn[Demand];congruence]end].
 all:try solve[match goal with H:C.step(C.Release ?w)?counter=Some(?next,?ev)|-_=>
   destruct(release w counter next ev H)as[Before After];
   eapply replace;[exact Old|right;exact Before|exact I]end].
Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->Good s->Good out.
Proof. intro Run;induction Run;intro Valid;[exact Valid|apply IHRun;exact(step _ _ _ _ _ _ _ _ _ Valid H)]. Qed.
Theorem initial_runs core fe pcs stride t0 count n events out:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->Good out.
Proof. intro Run;exact(runs _ _ _ _ _ _ _ _ Run(initial stride count n)). Qed.
Theorem put_count s w k n line:Good s->C.Good(M.counter s)->nth_error(M.gates s)w=Some(M.Put k n line)->
 C.phase(M.counter s)=C.Counted w n /\ n=C.count(M.counter s) /\ C.lastLine(M.counter s)<n.
Proof.
 intros Linked Counter Get;pose proof(Linked w(M.Put k n line)Get)as Phase;cbn[Demand]in Phase.
 split;[exact Phase|destruct Counter as[_[_[_ Owned]]];rewrite Phase in Owned;exact Owned].
Qed.
Theorem cleanup s w error:Good s->nth_error(M.gates s)w=Some(M.Unlock error)->
 exists out,M.unlock w s=Some out /\ C.phase(M.counter out)=C.Unlocked /\
 C.count(M.counter out)=C.count(M.counter s) /\ C.cell(M.counter out)=C.cell(M.counter s) /\
 nth_error(M.gates out)w=Some(match error with None=>M.Ready|Some error=>M.Failed error end).
Proof.
 intros Linked Get;pose proof(Linked w(M.Unlock error)Get)as Owned;cbn[Demand]in Owned.
 assert(Inside:(w<?length(M.gates s))=true)by(apply Nat.ltb_lt;apply nth_error_Some;rewrite Get;discriminate).
 destruct Owned as[n[Phase|Phase]];unfold M.unlock;rewrite Get;unfold C.step;rewrite Phase,Nat.eqb_refl.
 all:eexists;split;[reflexivity|].
 all:cbn[M.counter M.withCounter M.setGate C.phase C.count C.cell M.gates];
 repeat split;rewrite ExportRoundsSet.lookup,Nat.eqb_refl,Inside;reflexivity.
Qed.
End SourcePoolGateInvariant.
Print Assumptions SourcePoolGateInvariant.initial_runs.
Print Assumptions SourcePoolGateInvariant.put_count.
Print Assumptions SourcePoolGateInvariant.cleanup.
