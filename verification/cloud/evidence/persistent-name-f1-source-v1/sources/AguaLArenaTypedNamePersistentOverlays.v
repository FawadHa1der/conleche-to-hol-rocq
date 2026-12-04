(** Source-only F1 companion: concrete persistent append/checked interning
    preserves numeric representability and source-string validity for all
    three constructors. Inserted-payload obligations are explicit and are
    required only on a persistent miss; hits retain the original store.
    No WF premise is asserted at a flag-cleared image. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOps.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameStringBytes AguaLArenaTypedNamePersistentOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePersistentOverlays.

Definition NViewNumbersFit (v:NNodeView) : Prop := match v with
 | NAnonymous=>True | NString _ _=>True | NNumber _ number=>NameNumberFits number end.

Lemma n_table_push_numbers_fit tb v d h :
 NTableNumbersFit tb -> NViewNumbersFit v -> NTableNumbersFit(nTablePush tb v d h).
Proof.
 intros Before Query;destruct v as[|parent bytes|parent number].
 - exact Before.
 - exact Before.
 - intros i p n Row.
   change(nth_error(nodes(nNums tb)++[(parent,number)])i=Some(p,n))in Row.
   rewrite n_nth_error_append_one in Row.
   destruct(Nat.eqb i(List.length(nodes(nNums tb)))).
   + injection Row as Parent Number;subst p n;exact Query.
   + exact(Before i p n Row).
Qed.

Theorem n_persistent_append_numbers_fit hashes st v :
 NStoreNumbersFit st -> NViewNumbersFit v ->
 NStoreNumbersFit(nPersistentAppend hashes st v).
Proof.
 intros[Persistent Scratch]Query;unfold NStoreNumbersFit.
 cbn[nPersistentAppend nPers nScr];split;[|exact Scratch].
 apply n_table_push_numbers_fit;assumption.
Qed.

Theorem n_persistent_append_strings_valid hashes st v :
 NStoreStringsValid st -> NViewStringsValid v ->
 NStoreStringsValid(nPersistentAppend hashes st v).
Proof.
 intros[Persistent Scratch]Query;unfold NStoreStringsValid.
 cbn[nPersistentAppend nPers nScr];split;[|exact Scratch].
 apply n_table_push_strings_valid;assumption.
Qed.

Theorem n_persistent_checked_numbers_fit hashes st v h after :
 NStoreNumbersFit st ->
 (nTableFind(nPers st)v=None -> NViewNumbersFit v) ->
 nPersistentInternChecked hashes st v=Some(h,after) -> NStoreNumbersFit after.
Proof.
 intros Before Inserted Checked;unfold nPersistentInternChecked in Checked.
 destruct(nTableFind(nPers st)v)as[found|]eqn:Find.
 - injection Checked as Handle Store;subst after;exact Before.
 - destruct(Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap);[|discriminate].
   injection Checked as Handle Store;subst after.
   apply n_persistent_append_numbers_fit;[exact Before|apply Inserted;rewrite ?Find;reflexivity].
Qed.

Theorem n_persistent_checked_strings_valid hashes st v h after :
 NStoreStringsValid st ->
 (nTableFind(nPers st)v=None -> NViewStringsValid v) ->
 nPersistentInternChecked hashes st v=Some(h,after) -> NStoreStringsValid after.
Proof.
 intros Before Inserted Checked;unfold nPersistentInternChecked in Checked.
 destruct(nTableFind(nPers st)v)as[found|]eqn:Find.
 - injection Checked as Handle Store;subst after;exact Before.
 - destruct(Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap);[|discriminate].
   injection Checked as Handle Store;subst after.
   apply n_persistent_append_strings_valid;[exact Before|apply Inserted;rewrite ?Find;reflexivity].
Qed.

Theorem n_persistent_checked_overlays hashes st v h after :
 NStoreNumbersFit st -> NStoreStringsValid st ->
 (nTableFind(nPers st)v=None -> NViewNumbersFit v /\ NViewStringsValid v) ->
 nPersistentInternChecked hashes st v=Some(h,after) ->
 NStoreNumbersFit after /\ NStoreStringsValid after.
Proof.
 intros Numbers Strings Inserted Checked;split.
 - apply(n_persistent_checked_numbers_fit hashes st v h after Numbers);[|exact Checked].
   intro Miss;exact(proj1(Inserted Miss)).
 - apply(n_persistent_checked_strings_valid hashes st v h after Strings);[|exact Checked].
   intro Miss;exact(proj2(Inserted Miss)).
Qed.

End AguaLArenaTypedNamePersistentOverlays.
Print Assumptions AguaLArenaTypedNamePersistentOverlays.n_table_push_numbers_fit.
Print Assumptions AguaLArenaTypedNamePersistentOverlays.n_persistent_append_numbers_fit.
Print Assumptions AguaLArenaTypedNamePersistentOverlays.n_persistent_append_strings_valid.
Print Assumptions AguaLArenaTypedNamePersistentOverlays.n_persistent_checked_numbers_fit.
Print Assumptions AguaLArenaTypedNamePersistentOverlays.n_persistent_checked_strings_valid.
Print Assumptions AguaLArenaTypedNamePersistentOverlays.n_persistent_checked_overlays.
