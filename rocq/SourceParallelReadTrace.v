(** Compose actual extended-runtime executions, including locked reads, while retaining their visited
    endpoints. This transports initialized histories through literal
    call boundaries without supplying a separate caller execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadTrace.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem endpoints before visits after:SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->In before visits /\ In after visits.
Proof.
 intro Run;induction Run as[s|s mid visits out Step Rest IH];cbn[In];[split;left;reflexivity|destruct IH;split;[left;reflexivity|right;assumption]].
Qed.
Theorem append before first mid:SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before first mid->
 forall second after,SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs mid second after->
 exists joined,SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before joined after /\
 (forall state,In state first->In state joined) /\ (forall state,In state second->In state joined).
Proof.
 intro Run;induction Run as[s|s mid visits out Step Rest IH];intros second last Tail.
 - exists second;split;[exact Tail|split;[intros state[Same|Never];[subst state;exact(proj1(endpoints _ _ _ Tail))|contradiction]|auto]].
 - destruct(IH second last Tail)as(joined & Actual & First & Second).
   exists(s::joined);split;[eapply SourceParallelRuntimeReadMachine.more;[exact Step|exact Actual]|split].
   + intros state[Same|Inside];[left;exact Same|right;apply First;exact Inside].
   + intros state Inside;right;apply Second;exact Inside.
Qed.
End Program.
End SourceParallelReadTrace.
Print Assumptions SourceParallelReadTrace.append.
