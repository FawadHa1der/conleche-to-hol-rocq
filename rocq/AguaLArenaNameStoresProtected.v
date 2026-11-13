(** Every non-name constructor footprint preserves the complete shared name
    invariant, including the actual string pool and occupied hash slots. *)
From ConLeche Require Import AguaLArenaSchemas AguaLArenaNameStores AguaLArenaNameStoreObservation
  AguaLArenaProtectedObservations AguaLArenaProtectedNameStores.
Import AguaLArenaSchemas AguaLArenaNameStores AguaLArenaNameStoreObservation
  AguaLArenaProtectedObservations AguaLArenaProtectedNameStores.
Unset Implicit Arguments.
Module AguaLArenaNameStoresProtected.
Theorem name_stores_protected c graph m mf : c<>CAnon -> c<>CStr -> c<>CNum ->
  ConstructorFrame c m mf -> NameStores graph m -> NameStores graph mf.
Proof.
  intros A S N Frame [_ [Anon [Str Num]]]; apply name_stores_join.
  - eapply protected_name_anon; eassumption.
  - eapply protected_name_string; eassumption.
  - eapply protected_name_number; eassumption.
Qed.
Print Assumptions name_stores_protected.
End AguaLArenaNameStoresProtected.
