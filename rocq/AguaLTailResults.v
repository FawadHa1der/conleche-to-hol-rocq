(** A tail callee's wider result ABI supplies the caller's exact returned
    list. Source padding/truncation agrees with unchanged ABI words. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLCompileContext AguaLResultsContract AguaLPhysicalReturn AguaLTailSource.
Import X64Words X64 AguaLCompileContext AguaLResultsContract AguaLPhysicalReturn AguaLTailSource.
Set Implicit Arguments.
Module AguaLTailResults.
Theorem tail_result_out caller callee d vs : tab caller=tab callee -> (resultCount caller<=resultCount callee)%nat ->
  ResultOut callee vs d -> ResultOut caller (takeResults (resultCount caller) vs) d.
Proof.
  intros Table Count [_ Values]; split; [rewrite take_results_length; lia|].
  intros j J; rewrite take_results_nth by exact J.
  specialize (Values j ltac:(lia)); unfold ResultAt,resultAddr in *; rewrite Table; exact Values.
Qed.
Print Assumptions tail_result_out.
End AguaLTailResults.
