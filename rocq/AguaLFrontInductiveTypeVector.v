(** Ordered typed type objects occupy consecutive eleven-word records. The relation
    keeps ownership and full IndTypeRec metadata for every physical element. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame ScanTypes AguaLFrontInductiveWorkCode
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeLifetime.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame ScanTypes AguaLFrontInductiveWorkCode
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeLifetime.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeVector.
Definition typeAddress base index:=W(U base+11*Z.of_nat index).
Definition TypeVector m base records:=forall index record,nth_error records index=Some record->
 RecordOwned m(typeAddress base index)(W 11)/\TypeStored m(typeAddress base index)record.
Local Opaque U W add.
Theorem type_vector_empty m base:TypeVector m base [].
Proof. intros index record Found;rewrite nth_error_nil in Found;discriminate. Qed.
Theorem type_vector_retained m final base records:
 TypeVector m base records->WorkReady final 70->WorkReady final 71->
 U(readWord m(tier0 70)(W 0))<=U(readWord final(tier0 70)(W 0))->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0))->
 WorkPrefix m final 70(readWord m(tier0 70)(W 0))->WorkPrefix m final 71(readWord m(tier0 71)(W 0))->
 WordStoreFrame[70;71]%nat m final->TypeVector final base records.
Proof.
 intros Vector Ready Lists Growth ListGrowth Prefix ListPrefix Frame index record Found;destruct(Vector index record Found)as[Owned Stored].
 exact(type_stored_retained m final(typeAddress base index)record Owned Stored Ready Lists Growth ListGrowth Prefix ListPrefix Frame).
Qed.
Theorem type_vector_snoc m base records record:
 TypeVector m base records->RecordOwned m(typeAddress base(List.length records))(W 11)->
 TypeStored m(typeAddress base(List.length records))record->TypeVector m base(records++[record]).
Proof.
 intros Vector Owned Stored index value Found;destruct(Nat.lt_ge_cases index(List.length records))as[Inside|Outside].
 - rewrite nth_error_app1 in Found by exact Inside;exact(Vector index value Found).
 - rewrite nth_error_app2 in Found by exact Outside.
   assert(Equal:index=List.length records).
   { destruct(index-List.length records)%nat eqn:Offset;[lia|cbn[nth_error]in Found;rewrite nth_error_nil in Found;discriminate]. }
   subst index;rewrite Nat.sub_diag in Found;cbn[nth_error]in Found;injection Found as <-;split;assumption.
Qed.
End AguaLFrontInductiveTypeVector.
Print Assumptions AguaLFrontInductiveTypeVector.type_vector_snoc.
