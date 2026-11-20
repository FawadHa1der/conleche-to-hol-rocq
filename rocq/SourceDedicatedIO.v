(** Source-level observation of immediately awaiting one dedicated IO task.
    Pinned IO.asTask returns a Task (Except IO.Error A), and IO.wait returns
    that result.  The parent performs no external IO while awaiting it.
    Runtime task allocation/scheduling is a separate native refinement. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceIOEffects SourceIOTraceFacts SourceIOControl SourceIOPanic.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceDedicatedIO.
Definition await{A}(body:Program A):Program(Text+A):=
 catch(bind body(fun value=>Return(inr value)))(fun error=>Return(inl error)).
Inductive Completed{A}(body:Program A):Trace->Text+A->Prop:=
 |Returned:forall events value,Runs body events(Normal value)->Completed body events(inr value)
 |Errored:forall events error,Runs body events(Fault error)->Completed body events(inl error).
Theorem completed A(body:Program A)events result:
 Runs(await body)events(Normal result)->Completed body events result.
Proof.
 intro Run;destruct(catch_inv _ _ _ _ _ Run)as[[value[Equal First]]|[[error[before[after[Equal[First Last]]]]]|[code[Bad _]]]].
 - inversion Equal;subst value;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ First)
   as[value[before[after[Events[Body Last]]]]].
   inversion Last;subst;rewrite app_nil_r;constructor;exact Body.
 - inversion Last;subst;rewrite app_nil_r.
   destruct(bind_inv _ _ _ _ _ _ First)as[[value[first[last[Events[Body Done]]]]]|[[thrown[Same Body]]|[code[Bad _]]]].
   + inversion Done.
   + inversion Same;subst;constructor;exact Body.
   + discriminate.
 - discriminate.
Qed.
Theorem observed A(body:Program A)events result:
 Completed body events result->Runs(await body)events(Normal result).
Proof.
 intro Complete;destruct Complete;unfold await.
 - apply catch_normal;rewrite <-(app_nil_r events);eapply bind_normal;[exact H|constructor].
 - rewrite <-(app_nil_r events);eapply catch_fault;[apply bind_fault;exact H|constructor].
Qed.
Theorem no_exit A(body:Program A):NoExit body->NoExit(await body).
Proof. intro Good;apply no_exit_catch;[apply no_exit_bind;[exact Good|intro;constructor]|intro;constructor]. Qed.
Theorem panic A(body:Program A)events message:SourceIOPanic.Aborts body events message->
 SourceIOPanic.Aborts(await body)events message.
Proof. intro Abort;apply SourceIOPanic.catch_abort;apply SourceIOPanic.bind_abort;exact Abort. Qed.
End SourceDedicatedIO.
Print Assumptions SourceDedicatedIO.completed.
Print Assumptions SourceDedicatedIO.observed.
Print Assumptions SourceDedicatedIO.panic.
