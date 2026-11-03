(** Link the real emitted initialization prefix to the canonical source
    function-entry state. This is an initialization refinement, not yet a
    theorem about the compiled body, calls, or complete checker artifact. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Hoare AguaL AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignSemantics AguaLDefAssignEntry
  AguaLParameterEntry AguaLFunctionLocals AguaLFullFunctionEntry.
Import X64Hoare AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignSemantics AguaLDefAssignEntry
  AguaLParameterEntry AguaLFunctionLocals AguaLFullFunctionEntry.
Set Implicit Arguments.
Module AguaLFunctionEntryRefinement.
Theorem function_entry_refines c fd l d vs : ParameterEntryPre c fd l d vs ->
  (forall x,In x (stmtRV (AguaL.body fd)) -> (x<AguaL.nlocals fd)%nat) ->
  Triple (functionInitialization c fd) (fun t=>t=d)
    (fun t=>FunctionEntryResult c fd l d vs t /\ forall p n,
      Related (Post (fun x=>In x (needZero (AguaL.nparams fd) (AguaL.body fd)))
        (seq 0 (AguaL.nparams fd)) (fst (stmtDA (AguaL.body fd) (Some (seq 0 (AguaL.nparams fd))) nil)))
        (AguaL.exec p n (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs)))
        (AguaL.exec p n (AguaL.body fd) (entrySource fd l vs))).
Proof.
  intros P Bound; eapply triple_weaken; [intros t E; exact E| |apply functionInitialization_correct; exact P].
  intros t Entry; split; [exact Entry|]. intros p n; apply initialized_exec with (nl:=AguaL.nlocals fd).
  - rewrite (pe_count P); reflexivity.
  - exact Bound.
  - exact (fe_initialized Entry).
Qed.
Print Assumptions function_entry_refines.
End AguaLFunctionEntryRefinement.
