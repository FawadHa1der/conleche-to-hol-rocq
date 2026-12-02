(** Common traces compose with every original endpoint retained. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelCallerTrace.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma first before visits after:SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->In before visits.
Proof. intro Run;destruct Run;left;reflexivity. Qed.
Lemma last before visits after:SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->In after visits.
Proof. intro Run;induction Run;[left;reflexivity|right;exact IHRun]. Qed.
Theorem append before prefix middle suffix after:
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before prefix middle->
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs middle suffix after->exists visits,
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 (forall endpoint,In endpoint prefix \/ In endpoint suffix->In endpoint visits).
Proof.
 intro Prefix;induction Prefix as[s|s mid prefix out Step Rest IH];intro Suffix.
 - exists suffix;split;[exact Suffix|intros endpoint[[Equal|Impossible]|Member];[subst endpoint;eapply first;exact Suffix|contradiction|exact Member]].
 - destruct(IH Suffix)as[visits[Trace Members]];exists(s::visits);split;[eapply SourceParallelCallerMachine.more;[exact Step|exact Trace]|].
   intros endpoint[[Equal|Member]|Member];[left;exact Equal|right;apply Members;left;exact Member|right;apply Members;right;exact Member].
Qed.
End Program.
End SourceParallelCallerTrace.
