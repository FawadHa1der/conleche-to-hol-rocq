(** The actual finite physical search and the two literal workspace stores
    implement one source prelude pick, with exact selected-row publication. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontFullDeclarationArena AguaLDeclSourceNames AguaLPrepFind AguaLPrepFindFirst AguaLPrepFront
 AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareSearchPick.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLFrontFullDeclarationArena AguaLDeclSourceNames AguaLPrepFind AguaLPrepFindFirst AguaLPrepFront AguaLPrepFrontWriteMeaning
 AguaLPrepareCandidateMeaning AguaLPrepareSearchPick.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepFrontPick.
Theorem prep_front_pick graph levels m prefix suffix used out index pre key name:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m key name->
 FullDeclarationArena levels m(prefix++suffix)->U pre=Z.of_nat(List.length prefix)->
 PreparationWorkspace m out used(fullDeclarationCount m)->U index<U(fullDeclarationCount m)->
 let found:=prepFindResult(Z.to_nat(U(fullDeclarationCount m)-U pre))m used key pre in
 let next:=prepFrontWrite m out used index found in
 exists picked,SourcePrepareFront.pick name(preparationRemaining m used(List.length prefix)suffix)=
   (picked,preparationRemaining next used(List.length prefix)suffix)/\
 match picked with
 |Some declaration=>nth_error(prefix++suffix)(Z.to_nat(U(readWord next(tier0 200)(add out index))))=Some declaration
 |None=>readWord next(tier0 200)(add out index)=index
 end.
Proof.
 intros Stores Closed Key Arena Pre Geometry Index;cbn zeta.
 pose proof(proj1 Arena)as Count.
 assert(Prefix:U pre<=U(fullDeclarationCount m))by(rewrite Count,app_length,Nat2Z.inj_add,Pre;lia).
 assert(Length:U pre+Z.of_nat(Z.to_nat(U(fullDeclarationCount m)-U pre))=U(fullDeclarationCount m))by(rewrite Z2Nat.id by lia;lia).
 assert(Small:U pre+Z.of_nat(Z.to_nat(U(fullDeclarationCount m)-U pre))<wordModulus)by(rewrite Length;exact(proj2(U_range(fullDeclarationCount m)))).
 destruct(prep_find_first(Z.to_nat(U(fullDeclarationCount m)-U pre))m used key pre Small)
 as[[Found Missing]|[chosen[Found[Range[Match Earlier]]]]].
 - rewrite Found;exists None;split.
   + apply(preparation_source_missing levels m prefix suffix used out index name Arena Geometry Index).
     intros candidate Inside;rewrite <-(full_arena_candidate graph levels m(prefix++suffix)used key name candidate Stores Closed Key Arena ltac:(lia)).
     apply Missing;rewrite Length,Pre;exact Inside.
   + exact(prep_front_missing_output m out used(fullDeclarationCount m)index Geometry Index).
 - assert(Nonzero:add chosen(W 1)<>W 0)by exact(prep_found_nonzero(Z.to_nat(U(fullDeclarationCount m)-U pre))pre chosen Small Range).
   rewrite Length in Range.
   assert(SourceMatch:sourcePrepCandidate m used name(prefix++suffix)chosen=true).
   { rewrite <-(full_arena_candidate graph levels m(prefix++suffix)used key name chosen Stores Closed Key Arena ltac:(lia));exact Match. }
   assert(SourceEarlier:forall candidate,Z.of_nat(List.length prefix)<=U candidate<U chosen->sourcePrepCandidate m used name(prefix++suffix)candidate=false).
   { intros candidate Inside;rewrite <-(full_arena_candidate graph levels m(prefix++suffix)used key name candidate Stores Closed Key Arena ltac:(lia));apply Earlier;rewrite Pre;exact Inside. }
   destruct(preparation_source_found levels m prefix suffix used out index chosen name Arena Geometry Index ltac:(rewrite <-Pre;exact Range)Nonzero SourceMatch SourceEarlier)
   as[declaration[At Pick]].
   rewrite Found;exists(Some declaration);split;[exact Pick|].
   rewrite(prep_front_found_output m out used(fullDeclarationCount m)index chosen Geometry Index Nonzero);exact At.
Qed.
End AguaLPrepFrontPick.
Print Assumptions AguaLPrepFrontPick.prep_front_pick.
