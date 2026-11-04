(** The callee instruction segment is contained in the actual concatenated
    compileFunctions artifact whenever source lookup succeeds. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Parse X64Layout X64Hoare AguaL AguaLCompileContext AguaLCompileFunction AguaLProgramFunctionFacts.
Import ListNotations X64 X64Parse X64Layout X64Hoare AguaLCompileContext AguaLCompileFunction AguaLProgramFunctionFacts.
Set Implicit Arguments.
Module AguaLCompiledFunctions.
Theorem compiled_function_member p table default results stacks prog start f fd : In (f,fd) p ->
  Segment prog start (compileFunctions table default results stacks p) ->
  exists entry,Segment prog entry (compileFunction table default results stacks f fd).
Proof.
  revert start; induction p as [|[g gd] p IH]; intros start Member Code; [contradiction|].
  destruct Member as [Eq|Member].
  - inversion Eq; subst g gd; exists start; eapply segment_app_left; exact Code.
  - eapply IH; [exact Member|eapply segment_app_right; exact Code].
Qed.
Theorem compiled_function_lookup p table default results stacks prog start f fd : AguaL.lookup p f=Some fd ->
  Segment prog start (compileFunctions table default results stacks p) ->
  exists entry,Segment prog entry (compileFunction table default results stacks f fd).
Proof. intros Lookup Code; eapply compiled_function_member; [eapply function_lookup_member,Lookup|exact Code]. Qed.
Print Assumptions compiled_function_lookup.
End AguaLCompiledFunctions.
