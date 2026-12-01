(** The forward-scanned prelude and the separately audited source parser
    reconstruct exactly the same complete source state and eleven declarations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend SourcePreludeParse AguaLFrontAllFileRecord AguaLFrontPreludeRecords.
Import ListNotations AguaLFrontAllFileRecord AguaLFrontPreludeRecords.
Unset Implicit Arguments.
Module AguaLFrontPreludeReconstruction.
Theorem prelude_records_reconstructed:
 applyAllFileLines StateD_init preludeRecords=inr SourcePreludeParse.state.
Proof. vm_compute;reflexivity. Qed.
Theorem prelude_records_eleven rich:
 applyAllFileLines StateD_init preludeRecords=inr rich->List.length(st_decls rich)=11.
Proof.
 rewrite prelude_records_reconstructed;intro Same;injection Same as Same;subst rich;
 exact SourcePreludeParse.eleven_declarations.
Qed.
End AguaLFrontPreludeReconstruction.
Print Assumptions AguaLFrontPreludeReconstruction.prelude_records_eleven.
