(** Compiler WF exposes the actual callee lookup and both finite argument
    and destination constraints. No externally chosen callee is substituted. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLCompilerWF AguaLCompileContext AguaLCallArguments AguaLTightCallArguments AguaLTemps AguaLPhysicalReturnPre.
Import ListNotations AguaLCompilerWF AguaLCompileContext AguaLCallArguments AguaLTightCallArguments AguaLTemps AguaLPhysicalReturnPre.
Set Implicit Arguments.
Module AguaLWFCallFacts.
Theorem call_wf_parts p nl t xs f args : stmtWF p nl t (AguaL.Call xs f args)=true ->
  (forall x,In x xs -> (x<nl)%nat) /\ (List.length xs<=AguaLTable.AguaLTable.nres t)%nat /\
  forallb (exprWF nl t) args=true /\ exists fd,AguaL.lookup p f=Some fd /\ List.length args=AguaL.nparams fd.
Proof.
  cbn [stmtWF]; rewrite !andb_true_iff,Nat.leb_le.
  intros [[[Names Length] Args] Lookup]; split.
  - intros x X; apply Nat.ltb_lt; apply (proj1 (forallb_forall _ _) Names x X).
  - split; [exact Length|split; [exact Args|]].
    destruct (AguaL.lookup p f) as [fd|] eqn:Found; [exists fd; split; [reflexivity|apply Nat.eqb_eq,Lookup]|discriminate].
Qed.
Lemma call_stack_argument_count args budget : registerArguments args=false -> (callArgumentTemps args<=budget)%nat ->
  (List.length args<=budget)%nat.
Proof.
  intros Mode Bound; unfold callArgumentTemps in Bound; rewrite Mode in Bound.
  pose proof (@AguaLPhysicalReturnPre.AguaLPhysicalReturnPre.tempsArgs_slots args 0); lia.
Qed.
Print Assumptions call_wf_parts.
End AguaLWFCallFacts.
