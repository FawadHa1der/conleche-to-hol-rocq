(** Explicit slot-thunk queries used by commitOk/goodB. These queries do
    not apply the worker-view visibility cutoff: the source checks its
    own newly resolved slot. A missing array entry returns None; an
    unresolved present promise blocks instead. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredBase SourceDeferredPromiseLookup SourceDeferredPromiseTrace
 SourcePromiseArrayHistory SourcePromiseProtocol.
Unset Implicit Arguments.
Module SourcePromiseSlotProgram.
Module L:=SourceDeferredPromiseLookup.
Module T:=SourceDeferredPromiseTrace.
Module H:=SourcePromiseArrayHistory.
Module P:=SourcePromiseProtocol.
Inductive Program(A:Type):Type:=ret:A->Program A|read:nat->(option L.Slot->Program A)->Program A.
Fixpoint bind A B(program:Program A)(next:A->Program B):Program B:=match program with
 |ret _ value=>next value|read _ key continuation=>read B key(fun answer=>bind A B(continuation answer)next)end.
Fixpoint interpret A(program:Program A)(slots:SourceDeferredBase.Slots):A:=match program with
 |ret _ value=>value|read _ key continuation=>interpret A(continuation(nth_error slots key))slots end.
Theorem bind_interpret A B program next slots:interpret B(bind A B program next)slots=interpret B(next(interpret A program slots))slots.
Proof. induction program as[value|key continuation IH];cbn[bind interpret];[reflexivity|apply IH]. Qed.
Section Execution.
Variable A:Type.
Inductive Runs:Program A->list(P.State L.Slot)->A->list(P.State L.Slot)->Prop:=
 |returned:forall states value,Runs(ret A value)states value states
 |queried:forall states key continuation answer value out,L.slot states key=Some answer->Runs(continuation answer)states value out->
   Runs(read A key continuation)states value out
 |progress:forall states mid program value out,H.Step L.Slot states mid->Runs program mid value out->Runs program states value out.
Theorem history program states value out:Runs program states value out->H.Runs L.Slot states out.
Proof.
 intro Run;induction Run as[states value|states key continuation answer value out Read Rest IH|states mid program value out First Rest IH].
 - apply H.done.
 - exact IH.
 - eapply H.more;[exact First|exact IH].
Qed.
Theorem exact_view program states value out:Runs program states value out->H.Good L.Slot states->forall slots,L.Agrees out slots->
 interpret A program slots=value.
Proof.
 intro Run;induction Run as[states value|states key continuation answer value out Read Rest IH|states mid program value out First Rest IH];intros Good slots Agreement.
 - reflexivity.
 - pose proof(T.earlier states out slots(history _ _ _ _ Rest)Good Agreement)as Before.
   pose proof(L.slot_sound states slots key answer Before Read)as Exact;cbn[interpret];rewrite Exact;exact(IH Good slots Agreement).
 - apply IH;[exact(proj1(H.one L.Slot states mid First Good))|exact Agreement].
Qed.
Theorem completed program states value out:Runs program states value out->H.Good L.Slot states->interpret A program(T.snapshot out)=value.
Proof. intros Run Good;eapply exact_view;[exact Run|exact Good|apply T.agrees]. Qed.
Theorem retained program states value mid out:Runs program states value mid->H.Good L.Slot states->H.Runs L.Slot mid out->
 interpret A program(T.snapshot out)=value.
Proof.
 intros Run Good Later;pose proof(proj1(H.history L.Slot states mid(history _ _ _ _ Run)Good))as MidGood.
 eapply exact_view;[exact Run|exact Good|eapply T.earlier;[exact Later|exact MidGood|apply T.agrees]].
Qed.
End Execution.
End SourcePromiseSlotProgram.
Print Assumptions SourcePromiseSlotProgram.completed.
Print Assumptions SourcePromiseSlotProgram.retained.
