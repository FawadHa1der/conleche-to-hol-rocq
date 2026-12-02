(** The successful literal load prefix supplies semantic meanings for its
    destination locals, and hence the exact source-name comparisons. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLArenaNameGraph AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLNatDepsReads AguaLNatDepsValues.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLNatDepsReads.
Unset Implicit Arguments.
Module AguaLNatDepsLoadedNames.
Theorem at_position s amount names position name:
 NamedVector(heap s)(locals s 1)names->(position<amount)%nat->
 nth_error names position=Some name->
 FrontNameMeaning(heap(loadedAll s 0 amount))(locals(loadedAll s 0 amount)(position+2))name.
Proof.
 intros Vector Range Found;rewrite heap_preserved.
 rewrite(AguaLNatDepsValues.read amount 0 s position ltac:(lia)).
 exact(Vector position name Found).
Qed.
Theorem compared graph s amount names query position selected:
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamedVector(heap s)(locals s 1)names->FrontNameMeaning(heap s)(locals s 0)query->
 (position<amount)%nat->nth_error names position=Some selected->
 eqb(locals(loadedAll s 0 amount)0)(locals(loadedAll s 0 amount)(position+2))=
 Syntax.Name_eqb query selected.
Proof.
 intros Stores Closed Vector Query Range Found.
 rewrite(untouched amount 0 s 0 ltac:(lia)).
 rewrite(AguaLNatDepsValues.read amount 0 s position ltac:(lia)).
 exact(comparison graph(heap s)(locals s 1)names(locals s 0)query Stores Closed Vector Query position selected Found).
Qed.
Theorem selected_values m(localValues:nat->word)(names:nat->Syntax.Name)(indices:list nat):
 Forall(fun index=>FrontNameMeaning m(localValues index)(names index))indices->
 Forall2(FrontNameMeaning m)(map localValues indices)(map names indices).
Proof.
 intro Related;induction Related;cbn[map];constructor;assumption.
Qed.
End AguaLNatDepsLoadedNames.
Print Assumptions AguaLNatDepsLoadedNames.at_position.
Print Assumptions AguaLNatDepsLoadedNames.compared.
