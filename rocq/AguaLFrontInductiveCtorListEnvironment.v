(** Ctor vectors survive the common physical two-arena list lifetime. *)
From ConLeche Require Import AguaLFrontInductiveCtorVector AguaLFrontInductiveRecListEnvironment.
Import AguaLFrontInductiveCtorVector AguaLFrontInductiveRecListEnvironment.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorListEnvironment.
Theorem ctor_list_vector_retained m final base records:
 RecListPreserved m final->CtorVector m base records->CtorVector final base records.
Proof.
 intros[Ready Lists Growth ListGrowth Prefix ListPrefix Frame]Vector.
 exact(ctor_vector_retained m final base records Vector Ready Lists Growth ListGrowth Prefix ListPrefix Frame).
Qed.
End AguaLFrontInductiveCtorListEnvironment.
Print Assumptions AguaLFrontInductiveCtorListEnvironment.ctor_list_vector_retained.
