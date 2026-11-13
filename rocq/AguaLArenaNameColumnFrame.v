(** Separate metadata-column writes and non-name record appends preserve
    every live name, full cons store and physical pool component. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaWriteRecord
  AguaLArenaAppend AguaLArenaProtectedAppend AguaLArenaNameStores AguaLArenaNameStoresProtected AguaLArenaNameArrayObservation.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaWriteRecord AguaLArenaAppend
  AguaLArenaProtectedAppend AguaLArenaNameStores AguaLArenaNameStoresProtected AguaLArenaNameArrayObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameColumnFrame.
Theorem name_array_column m col t i v : ~NameArray col -> NameArrayFrame m (set64 m (tierA col t) i v).
Proof.
  intros Separate a Live; apply words_set64_other; intro Eq.
  apply (f_equal arr) in Eq; cbn [tierA arr] in Eq; apply Separate; rewrite <-Eq; exact Live.
Qed.
Theorem name_stores_column graph m col t i v : ~NameArray col -> NameStores graph m ->
  NameStores graph (set64 m (tierA col t) i v).
Proof. intros Separate All; eapply name_stores_array_frame; [apply name_array_column; exact Separate|exact All]. Qed.
Theorem name_stores_append graph c m t vs j i q : c<>CAnon -> c<>CStr -> c<>CNum -> U t<2 ->
  NameStores graph m -> NameStores graph (appendRecord (constructorSchema c) m t vs j i q).
Proof.
  intros A S N T All; apply name_stores_protected with (c:=c) (m:=m); try assumption.
  apply append_constructor_frame; exact T.
Qed.
Print Assumptions name_stores_column.
Print Assumptions name_stores_append.
End AguaLArenaNameColumnFrame.
