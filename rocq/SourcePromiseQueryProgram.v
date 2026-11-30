(** Explicit constant/raw-table queries for checker evaluation. Each
    query waits until the actual deferred lookup returns; promise steps
    may interleave before any query. Every completed evaluation equals
    the pure evaluation in its final logical promise view. Concrete
    checker programs must be translated and proved equal separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceDeferredPromiseLookup
 SourceDeferredPromiseTrace SourceDeferredPromiseReadStable SourcePromiseArrayHistory SourcePromiseProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseQueryProgram.
Module L:=SourceDeferredPromiseLookup.
Module T:=SourceDeferredPromiseTrace.
Module H:=SourcePromiseArrayHistory.
Module P:=SourcePromiseProtocol.
Inductive Program(A:Type):Type:=
 |ret:A->Program A
 |constant:Name->(option ConstantInfo->Program A)->Program A
 |table:Name->(option ProjTable->Program A)->Program A.
Fixpoint bind A B(program:Program A)(next:A->Program B):Program B:=match program with
 |ret _ value=>next value
 |constant _ name continuation=>constant B name(fun answer=>bind A B(continuation answer)next)
 |table _ name continuation=>table B name(fun answer=>bind A B(continuation answer)next)end.
Fixpoint interpret A(program:Program A)(constants:Name->option ConstantInfo)(tables:Name->option ProjTable):A:=
 match program with
 |ret _ value=>value
 |constant _ name continuation=>interpret A(continuation(constants name))constants tables
 |table _ name continuation=>interpret A(continuation(tables name))constants tables end.
Theorem bind_interpret A B program next constants tables:
 interpret B(bind A B program next)constants tables=
 interpret B(next(interpret A program constants tables))constants tables.
Proof.
 induction program as[value|name continuation IH|name continuation IH];cbn[bind interpret];[reflexivity|apply IH|apply IH].
Qed.
Theorem congruent A program constants other tables more:
 (forall name,constants name=other name)->(forall name,tables name=more name)->
 interpret A program constants tables=interpret A program other more.
Proof.
 intros Same Tables;induction program as[value|name continuation IH|name continuation IH];cbn[interpret].
 - reflexivity.
 - rewrite Same;apply IH.
 - rewrite Tables;apply IH.
Qed.
Section Execution.
Variables(hash:Name->nat)(base:SourceDeferredBase.BaseIdx)(below:nat)(A:Type).
Inductive Runs:Program A->list(P.State L.Slot)->list T.Observation->A->list(P.State L.Slot)->Prop:=
 |returned:forall states value,Runs(ret A value)states[]value states
 |read_constant:forall states name continuation answer events value out,
   L.constant hash base states below name=Some answer->Runs(continuation answer)states events value out->
   Runs(constant A name continuation)states(T.Constant below name answer::events)value out
 |read_table:forall states name continuation answer events value out,
   L.table hash base states below name=Some answer->Runs(continuation answer)states events value out->
   Runs(table A name continuation)states(T.Table below name answer::events)value out
 |progress:forall states mid program events value out,H.Step L.Slot states mid->Runs program mid events value out->
   Runs program states events value out.
Theorem trace program states events value out:Runs program states events value out->T.Trace hash base states events out.
Proof.
 intro Run;induction Run as[states value|states name continuation answer events value out Read Rest IH|
 states name continuation answer events value out Read Rest IH|states mid program events value out First Rest IH].
 - apply T.done.
 - eapply T.observe;[exact Read|exact IH].
 - eapply T.observe;[exact Read|exact IH].
 - eapply T.advance;[exact First|exact IH].
Qed.
Theorem exact_view program states events value out:Runs program states events value out->
 H.Good L.Slot states->forall slots,L.Agrees out slots->
 interpret A program(SourceDeferredBase.find hash base slots below)(SourceDeferredBase.findTable hash base slots below)=value.
Proof.
 intro Run;induction Run as[states value|states name continuation answer events value out Read Rest IH|
 states name continuation answer events value out Read Rest IH|states mid program events value out First Rest IH];intros Good slots Agreement.
 - reflexivity.
 - pose proof(T.earlier states out slots(T.progress hash base states events out(trace _ _ _ _ _ Rest))Good Agreement)as Before.
   pose proof(L.constant_sound hash base states slots below name answer Before Read)as Exact.
   cbn[interpret];rewrite Exact;exact(IH Good slots Agreement).
 - pose proof(T.earlier states out slots(T.progress hash base states events out(trace _ _ _ _ _ Rest))Good Agreement)as Before.
   pose proof(L.table_sound hash base states slots below name answer Before Read)as Exact.
   cbn[interpret];rewrite Exact;exact(IH Good slots Agreement).
 - apply IH;[exact(proj1(H.one L.Slot states mid First Good))|exact Agreement].
Qed.
Theorem completed program states events value out:Runs program states events value out->H.Good L.Slot states->
 interpret A program(SourceDeferredBase.find hash base(T.snapshot out)below)(SourceDeferredBase.findTable hash base(T.snapshot out)below)=value.
Proof. intros Run Good;eapply exact_view;[exact Run|exact Good|apply T.agrees]. Qed.
End Execution.
Theorem bind_runs hash base below A B program states first value mid next second result out:
 Runs hash base below A program states first value mid->Runs hash base below B(next value)mid second result out->
 Runs hash base below B(bind A B program next)states(first++second)result out.
Proof.
 intro Run;induction Run as[states value|states name continuation answer events value stop Read Rest IH|
 states name continuation answer events value stop Read Rest IH|states mid program events value stop First Rest IH];intro Tail;cbn[bind app].
 - exact Tail.
 - eapply read_constant;[exact Read|apply IH;exact Tail].
 - eapply read_table;[exact Read|apply IH;exact Tail].
 - eapply progress;[exact First|apply IH;exact Tail].
Qed.
End SourcePromiseQueryProgram.
Print Assumptions SourcePromiseQueryProgram.completed.
Print Assumptions SourcePromiseQueryProgram.bind_runs.
