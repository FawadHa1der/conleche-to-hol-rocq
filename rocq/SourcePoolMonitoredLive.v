(** Every integrated live report cursor is valid for the live arrays,
    including arbitrary interleaved start/current/idle writes. A report
    finishes exactly when its sequential reads are complete. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolLive SourcePoolLiveFacts ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredLive.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module L:=SourcePoolLive.
Module F:=SourcePoolLiveFacts.
Definition Demand live gate:=match gate with M.Report _ _ _ _ cursor=>F.Valid live cursor|_=>True end.
Definition Linked live gates:=forall w gate,nth_error gates w=Some gate->Demand live gate.
Definition Good s:=Linked(M.live s)(M.gates s).
Lemma same_length before after cursor:length(L.current after)=length(L.current before)->
 F.Valid before cursor->F.Valid after cursor.
Proof. intros Size Valid;unfold F.Valid in*;rewrite Size;exact Valid. Qed.
Lemma transport before after gate:length(L.current after)=length(L.current before)->Demand before gate->Demand after gate.
Proof. intros Size Valid;destruct gate;try exact I;exact(same_length before after cursor Size Valid). Qed.
Lemma replace before after gates w gate:Linked before gates->length(L.current after)=length(L.current before)->
 Demand after gate->Linked after(ExportRoundsSet.set M.Gate gates w gate).
Proof.
 intros Old Size New j g Get;rewrite ExportRoundsSet.lookup in Get;destruct(j=?w)eqn:Same.
 - apply PeanoNat.Nat.eqb_eq in Same;subst j;destruct(w<?length gates);inversion Get;subst;exact New.
 - exact(transport before after g Size(Old j g Get)).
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
 all:cbn[M.gates M.live];try exact Old.
 all:eapply replace;[exact Old|cbn[L.start L.active L.idle L.current];try rewrite ExportRoundsSet.size;reflexivity|].
 all:try exact I;try apply F.initial.
 all:match goal with Get:nth_error ?gs ?w=Some(M.Report ?k ?n ?ms ?ns ?cursor),
 Read:L.read ?ns ?live ?cursor=Some(?next,?event,?reading)|-_=>
 exact(F.read_valid ns live cursor next event reading(Old w(M.Report k n ms ns cursor)Get)Read)end.
Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->Good s->Good out.
Proof. intro Run;induction Run;intro Valid;[exact Valid|apply IHRun;exact(step _ _ _ _ _ _ _ _ _ Valid H)]. Qed.
Theorem initial_runs core fe pcs stride t0 count n events out:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->Good out.
Proof. intro Run;exact(runs _ _ _ _ _ _ _ _ Run(initial stride count n)). Qed.
Theorem finished s w k n ms ns cursor:Good s->nth_error(M.gates s)w=Some(M.Report k n ms ns cursor)->
 L.read ns(M.live s)cursor=None<->L.finished(M.live s)cursor=true.
Proof. intros;apply F.read_none. Qed.
End SourcePoolMonitoredLive.
Print Assumptions SourcePoolMonitoredLive.initial_runs.
