(** Every visited runtime state has an actual prefix and suffix. This is
    used to transport read provenance along the very same execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeTraceCut.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem cut before visits after:SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 forall endpoint,In endpoint visits->exists prefix suffix,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before prefix endpoint /\
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs endpoint suffix after.
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH];intros endpoint Member.
 - destruct Member as[Same|Never];[subst endpoint;exists[s],[s];split;constructor|contradiction].
 - destruct Member as[Same|Later].
   + subst endpoint;exists[s],(s::visits);split;[constructor|eapply SourceParallelRuntimeMachine.more;[exact First|exact Rest]].
   + destruct(IH endpoint Later)as[prefix[suffix[Prefix Suffix]]].
     exists(s::prefix),suffix;split;[eapply SourceParallelRuntimeMachine.more;[exact First|exact Prefix]|exact Suffix].
Qed.
End Program.
End SourceParallelRuntimeTraceCut.
Print Assumptions SourceParallelRuntimeTraceCut.cut.
