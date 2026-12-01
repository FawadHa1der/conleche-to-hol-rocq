(** The claiming actor may execute its actual local query instructions
    while other installers run. Before its own promise-changing resolver
    instruction, both the held claim and its promise remain unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseClaimedScheduler SourcePromiseClaimedPhase
 SourcePromiseForeignScheduler SourcePromiseFineSchedulerExecution SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseClaimedInterleave.
Module C:=SourcePromiseClaimedScheduler.
Module P:=SourcePromiseClaimedPhase.
Module F:=SourcePromiseForeignScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module B:=SourceParallelInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs observer:nat).
Inductive Runs:S.State->S.State->Prop:=
 |done:forall s,Runs s s
 |foreign:forall s mid out,F.Step mode fuel pins ds hash parts base gate jobs observer s mid->Runs mid out->Runs s out
 |local:forall s phase out,
   P.Step mode fuel pins ds hash parts(S.records s)observer(B.promises(S.body s))(S.workers s observer)
    (B.promises(S.body s))phase->
   Runs(S.working s observer(B.promises(S.body s))phase)out->Runs s out.
Theorem history key before after:Runs before after->F.Valid before->P.Owns(S.records before)observer key->
 F.Valid after /\ P.Owns(S.records after)observer key /\
 nth_error(B.promises(S.body after))key=nth_error(B.promises(S.body before))key.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH|s phase out Local Rest IH];intros Good Held.
 - split;[exact Good|split;[exact Held|reflexivity]].
 - destruct(F.retained mode fuel pins ds hash parts base gate jobs observer key s mid First Good Held)
   as[Mid[Owned Same]].
   destruct(IH Mid Owned)as[Last[Final Equal]];split;[exact Last|split;[exact Final|congruence]].
 - exact(IH Good Held).
Qed.
Theorem foreign_history before after:F.Runs mode fuel pins ds hash parts base gate jobs observer before after->Runs before after.
Proof. intro Run;induction Run;[constructor|eapply foreign;eassumption]. Qed.
Theorem actual before after:Runs before after->exists visits,
 C.Trace mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest[visits Tail]|s phase out Local Rest[visits Tail]].
 - exists(s::nil);constructor.
 - exists(s::visits);eapply C.more;[eapply F.actual;exact First|exact Tail].
 - exists(s::visits);eapply C.more;[apply C.worker;exact Local|exact Tail].
Qed.
End Program.
End SourcePromiseClaimedInterleave.
