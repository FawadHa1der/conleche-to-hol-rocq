(** Finite timed schedules and array facts used by their construction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolTimedTasks ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedSchedule.
Module T:=SourcePoolTimedTasks.
Lemma set_twice A(xs:list A):forall w first last,
 ExportRoundsSet.set A(ExportRoundsSet.set A xs w first)w last=ExportRoundsSet.set A xs w last.
Proof. induction xs;intros[|w]first last;cbn[ExportRoundsSet.set];try reflexivity;f_equal;apply IHxs. Qed.
Lemma set_at A(xs:list A)w old next:nth_error xs w=Some old->
 nth_error(ExportRoundsSet.set A xs w next)w=Some next.
Proof.
 intro Get;assert(Inside:(w<?length xs)=true)by(apply Nat.ltb_lt;apply nth_error_Some;rewrite Get;discriminate).
 rewrite ExportRoundsSet.lookup,Nat.eqb_refl,Inside;reflexivity.
Qed.
Theorem one core fe pcs action s out:T.step core fe pcs action s=Some out->
 T.Runs core fe pcs s(T.events action)out.
Proof. intro Step;rewrite <-(app_nil_r(T.events action));eapply T.more;[exact Step|constructor]. Qed.
Theorem trans core fe pcs s first mid last out:T.Runs core fe pcs s first mid->
 T.Runs core fe pcs mid last out->T.Runs core fe pcs s(first++last)out.
Proof. intro Run;induction Run;intro Rest;[exact Rest|rewrite <-app_assoc;eapply T.more;[exact H|apply IHRun;exact Rest]]. Qed.
End SourcePoolTimedSchedule.
