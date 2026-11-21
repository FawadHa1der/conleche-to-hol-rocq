(** The complete physical source state preserves old name and expression
    interpretations across declaration-storage writes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback AguaLFrontNameMeaning AguaLFrontDeclRowMeaning.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback AguaLFrontNameMeaning AguaLFrontDeclRowMeaning.
Unset Implicit Arguments.
Module AguaLFrontDeclMeaningFrame.
Theorem declaration_name_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 forall h name,FrontNameMeaning m h name->FrontNameMeaning final h name.
Proof.
 intros Before After h name[fuel Read];exists fuel.
 pose proof(state_names _ _ _(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before)))as Names.
 pose proof(state_names _ _ _(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After)))as Names'.
 rewrite(name_memory_syntax_readback names final fuel h Names').
 rewrite(name_memory_syntax_readback names m fuel h Names)in Read;exact Read.
Qed.
Theorem declaration_expression_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 forall h value,FullExpressionReadback levels m h value->FullExpressionReadback levels final h value.
Proof.
 intros[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals]
 [[Shared' Pool' NameBounds' LitBounds' ListBounds' Lists' Observed' Stores' Consts' Exprs' Levels' Names']Literals']
 h value[nf[lf[ef Read]]].
 pose proof(full_memory_expr_readback levels graph m nf lf ef h value Observed Read)as Meaning.
 assert(After:FullMemoryExprMeaning levels graph final nf lf h value).
 { eapply full_memory_expr_meaning_extend;try exact Meaning;try exact(state_names _ _ _ Shared);
   try exact(state_names _ _ _ Shared');try apply Nat.le_refl.
   - exact(universe_list_store_observed lists m(proj1 Lists)).
   - exact(universe_list_store_observed lists final(proj1 Lists')).
   - intros handle values Found;exact Found.
   - intros handle datum Found;exact Found. }
 destruct(full_type_readback levels graph final nf lf h value Observed' After)as[ef' Read'];exists nf,lf,ef';exact Read'.
Qed.
End AguaLFrontDeclMeaningFrame.
Print Assumptions AguaLFrontDeclMeaningFrame.declaration_expression_frame.
