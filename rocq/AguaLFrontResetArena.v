(** Reset retains every allocated ordinary and inductive declaration row,
    including all parameter slices and actual name/expression readbacks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed AguaLFrontParamPutRoom
 AguaLFrontResetCode AguaLFrontResetCalls AguaLFrontResetFrame AguaLFrontResetState.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed AguaLFrontParamPutRoom
 AguaLFrontResetCode AguaLFrontResetCalls AguaLFrontResetFrame AguaLFrontResetState.
Unset Implicit Arguments.
Module AguaLFrontResetArena.
Theorem reset_full_declaration_arena names levels lists graph persistent scratch m handles nameHandles levelHandles st declarations:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->
 ResetSparseAccepted(frontResetPrefix m)->ParamReady m->
 FullDeclarationArena levels m declarations->FullDeclarationArena levels(frontResetMemory m)declarations.
Proof.
 intros Before Accepted Ready Arena.
 eapply(full_declaration_mixed_arena names names levels levels lists lists graph graph persistent persistent scratch scratch
 m(frontResetMemory m)handles[]nameHandles[]levelHandles[]st(clearedSourceState st)declarations).
 - exact Before.
 - exact(reset_ten_source names levels lists graph persistent scratch m handles nameHandles levelHandles st Before Accepted).
 - unfold NameViewsExtend;intros;assumption.
 - unfold LevelViewsExtend;intros;assumption.
 - unfold UniverseListViewsExtend;intros;assumption.
 - unfold ExprViewsExtend;intros;assumption.
 - apply reset_arrays;discriminate.
 - apply reset_arrays;discriminate.
 - exact Ready.
 - exact Arena.
Qed.
End AguaLFrontResetArena.
Print Assumptions AguaLFrontResetArena.reset_full_declaration_arena.
