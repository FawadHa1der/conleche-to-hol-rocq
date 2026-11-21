(** Type vectors survive the common physical two-arena list lifetime. *)
From ConLeche Require Import AguaLFrontInductiveTypeVector AguaLFrontInductiveRecListEnvironment.
Import AguaLFrontInductiveTypeVector AguaLFrontInductiveRecListEnvironment.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeListEnvironment.
Theorem type_list_vector_retained m final base records:
 RecListPreserved m final->TypeVector m base records->TypeVector final base records.
Proof.
 intros[Ready Lists Growth ListGrowth Prefix ListPrefix Frame]Vector.
 exact(type_vector_retained m final base records Vector Ready Lists Growth ListGrowth Prefix ListPrefix Frame).
Qed.
End AguaLFrontInductiveTypeListEnvironment.
Print Assumptions AguaLFrontInductiveTypeListEnvironment.type_list_vector_retained.
