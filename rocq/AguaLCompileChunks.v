(** Combine kernel-checked compilation equalities without reevaluating the
    entire checker at once. Every chunk carries its actual parser proof. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Parse AguaL AguaLCompileFunction.
Import ListNotations X64 X64Parse AguaLCompileFunction.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCompileChunks.
Definition CompiledChunks table defaultResults results stacks (p:AguaL.program) cs :=
  Forall2 (fun fd c=>compileFunction table defaultResults results stacks (fst fd) (snd fd)=code (chunkFile c)) p cs.
Theorem compiled_chunks_correct table defaultResults results stacks p cs :
  CompiledChunks table defaultResults results stacks p cs ->
  compileFunctions table defaultResults results stacks p=code (joinsFile cs).
Proof.
  intro H; induction H as [|[f fd] c p cs Eq Tail IH]; [reflexivity|].
  change ((compileFunction table defaultResults results stacks f fd++compileFunctions table defaultResults results stacks p)=
    (code (chunkFile c)++code (joinsFile cs))). cbn [fst snd] in Eq; rewrite Eq,IH; reflexivity.
Qed.
Lemma compiled_chunks_app table defaultResults results stacks p q cs ds :
  CompiledChunks table defaultResults results stacks p cs ->
  CompiledChunks table defaultResults results stacks q ds ->
  CompiledChunks table defaultResults results stacks (p++q) (cs++ds).
Proof. intros A B; apply Forall2_app; assumption. Qed.
Print Assumptions compiled_chunks_correct.
End AguaLCompileChunks.
