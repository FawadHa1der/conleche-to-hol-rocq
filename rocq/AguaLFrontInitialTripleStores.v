(** Seven complete stores are seeded by actual empty arena initialization,
    then preserved by the real nullary and ID operations in front_init. *)
From ConLeche Require Import AguaLArenaSchemas AguaLArenaSchema AguaLArenaInitialStorage AguaLArenaExprGraph AguaLArenaTripleExprLayout
 AguaLArenaConstructorReadFrame AguaLArenaProtectedObservations AguaLMetadataTripleReadFrame AguaLFrontIdFrame
 AguaLFrontBasicExprStores AguaLFrontBasicStoreFrames AguaLFrontInitialBasicStores AguaLFrontTripleExprStores.
Import AguaLArenaSchemas AguaLArenaSchema AguaLArenaInitialStorage AguaLArenaExprGraph AguaLArenaTripleExprLayout
 AguaLArenaConstructorReadFrame AguaLArenaProtectedObservations AguaLMetadataTripleReadFrame AguaLFrontIdFrame
 AguaLFrontBasicExprStores AguaLFrontBasicStoreFrames AguaLFrontInitialBasicStores AguaLFrontTripleExprStores.
Unset Implicit Arguments.
Module AguaLFrontInitialTripleStores.
Theorem empty_triple_stores m:EmptyConstructorStores m->TripleExprStores emptyExprGraph m.
Proof.
 intro Stores;constructor;[apply empty_basic_stores;exact Stores|].
 intro kind;destruct kind;first[exact(Stores CLet _ _ _ _ _ _)|exact(Stores CProj _ _ _ _ _ _)].
Qed.
Theorem triple_stores_nullary c graph m mf:(c=CAnon \/c=CZero)->ConstructorFrame c m mf->TripleExprStores graph m->TripleExprStores graph mf.
Proof.
 intros Which Frame[Basic Triples];constructor.
 - apply basic_stores_nullary with(c:=c)(m:=m);assumption.
 - intro kind;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m).
   + apply constructor_read_frame with(c:=c);[destruct Which;subst c;destruct kind;discriminate|exact Frame].
   + exact(Triples kind).
Qed.
Theorem triple_stores_name_level_id graph m mf:FrontIdFrame m mf->TripleExprStores graph m->TripleExprStores graph mf.
Proof.
 intros Frame[Basic Triples];constructor.
 - apply basic_stores_name_level_id with(m:=m);assumption.
 - intro kind;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m);[apply front_id_store_frame;exact Frame|exact(Triples kind)].
Qed.
End AguaLFrontInitialTripleStores.
Print Assumptions AguaLFrontInitialTripleStores.empty_triple_stores.
Print Assumptions AguaLFrontInitialTripleStores.triple_stores_nullary.
Print Assumptions AguaLFrontInitialTripleStores.triple_stores_name_level_id.
