(** Recursor-list execution grows two real arenas while retaining every old
    allocation, including nested rule vectors referenced by earlier records. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecListEnvironment.
Record RecListPreserved m final:Prop:={
 rec_list_records:WorkReady final 70;
 rec_list_lists:WorkReady final 71;
 rec_list_record_growth:U(readWord m(tier0 70)(W 0))<=U(readWord final(tier0 70)(W 0));
 rec_list_list_growth:U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0));
 rec_list_record_prefix:WorkPrefix m final 70(readWord m(tier0 70)(W 0));
 rec_list_list_prefix:WorkPrefix m final 71(readWord m(tier0 71)(W 0));
 rec_list_frame:WordStoreFrame[70;71]%nat m final
}.
Local Opaque U W add.
Theorem rec_list_preserved_refl m:WorkReady m 70->WorkReady m 71->RecListPreserved m m.
Proof. intros Records Lists;constructor;try assumption;try lia;try(intros index Bound;reflexivity);apply word_store_refl. Qed.
Theorem rec_list_preserved_trans m middle final:RecListPreserved m middle->RecListPreserved middle final->RecListPreserved m final.
Proof.
 intros[ARecords ALists ARG ALG ARP ALP AF][BRecords BLists BRG BLG BRP BLP BF].
 constructor;try assumption;try lia.
 - intros index Bound;rewrite BRP;[apply ARP;exact Bound|lia].
 - intros index Bound;rewrite BLP;[apply ALP;exact Bound|lia].
 - eapply word_store_trans;[exact AF|exact BF].
Qed.
Theorem rec_list_vector_retained m final base records:
 RecListPreserved m final->RecVector m base records->RecVector final base records.
Proof.
 intros[Ready Lists Growth ListGrowth Prefix ListPrefix Frame]Vector.
 exact(rec_vector_retained m final base records Vector Ready Lists Growth ListGrowth Prefix ListPrefix Frame).
Qed.
End AguaLFrontInductiveRecListEnvironment.
Print Assumptions AguaLFrontInductiveRecListEnvironment.rec_list_preserved_trans.
