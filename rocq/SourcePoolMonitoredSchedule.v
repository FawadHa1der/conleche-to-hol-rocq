(** Composition and concrete gate updates for constructing monitored-pool
    schedules. Updating an existing worker does not change the worker array. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolTimedCounts ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredSchedule.
Module M:=SourcePoolMonitoredTasks.
Lemma array_twice A(xs:list A):forall w first last,
 ExportRoundsSet.set A(ExportRoundsSet.set A xs w first)w last=ExportRoundsSet.set A xs w last.
Proof. induction xs;intros[|w]first last;cbn[ExportRoundsSet.set];try reflexivity;f_equal;apply IHxs. Qed.
Theorem set_twice s w first last:M.setGate(M.setGate s w first)w last=M.setGate s w last.
Proof. unfold M.setGate;cbn[M.timed M.live M.counter M.gates M.waited];rewrite array_twice;reflexivity. Qed.
Theorem set_same s w gate:nth_error(M.gates s)w=Some gate->M.setGate s w gate=s.
Proof. intro Get;unfold M.setGate;rewrite(SourcePoolTimedCounts.set_same _ _ _ _ Get);destruct s;reflexivity. Qed.
Theorem set_at s w old next:nth_error(M.gates s)w=Some old->nth_error(M.gates(M.setGate s w next))w=Some next.
Proof.
 intro Get;assert(Inside:(w<?length(M.gates s))=true)by(apply Nat.ltb_lt;apply nth_error_Some;rewrite Get;discriminate).
 cbn[M.setGate M.gates];rewrite ExportRoundsSet.lookup,Nat.eqb_refl,Inside;reflexivity.
Qed.
Theorem one core fe pcs stride t0 action s out events:M.step core fe pcs stride t0 action s=Some(out,events)->
 M.Runs core fe pcs stride t0 s events out.
Proof. intro Step;rewrite <-(app_nil_r events);eapply M.more;[exact Step|constructor]. Qed.
Theorem trans core fe pcs stride t0 s first mid last out:M.Runs core fe pcs stride t0 s first mid->
 M.Runs core fe pcs stride t0 mid last out->M.Runs core fe pcs stride t0 s(first++last)out.
Proof.
 intro Run;induction Run;intro Rest;[exact Rest|rewrite <-app_assoc;eapply M.more;[exact H|apply IHRun;exact Rest]].
Qed.
End SourcePoolMonitoredSchedule.
