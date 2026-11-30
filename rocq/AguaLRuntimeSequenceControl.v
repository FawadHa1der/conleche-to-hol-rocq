(** Exact sequencing equalities used when an original conditional branch
    may either return or fall through to the following statement. *)
From ConLeche Require Import AguaL.
Import AguaL.
Unset Implicit Arguments.
Module AguaLRuntimeSequenceControl.
Theorem runtime_sequence_associate p k first second tail s:
 step p k(Seq(Seq first second)tail)s=step p k(Seq first(Seq second tail))s.
Proof.
 cbn[step];destruct(step p k first s)as[[result after]|error];cbn[bind];[destruct result|];reflexivity.
Qed.
Theorem runtime_true_branch p k test branch tail s:
 evalC test s=Ok true->step p k(Seq(Ite test branch Skip)tail)s=step p k(Seq branch tail)s.
Proof. intro Selected;cbn[step];rewrite Selected;reflexivity. Qed.
End AguaLRuntimeSequenceControl.
Print Assumptions AguaLRuntimeSequenceControl.runtime_sequence_associate.
