(** Complete auxiliary stores and allocated-slice bounds required by the
    concrete eight-expression frontend. Empty physical initialization seeds it. *)
From ConLeche Require Import AguaLArenaSchemas AguaLArenaInitialStorage AguaLArenaColumns AguaLArenaExprGraph
 AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaLiteralPoolBounded
 AguaLFrontConstantPrefixFrame AguaLFrontSevenAuxiliaryFrame AguaLFrontSevenAuxiliaryResources.
Import AguaLArenaSchemas AguaLArenaInitialStorage AguaLArenaColumns AguaLArenaExprGraph
 AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaLiteralPoolBounded
 AguaLFrontConstantPrefixFrame AguaLFrontSevenAuxiliaryFrame AguaLFrontSevenAuxiliaryResources.
Unset Implicit Arguments.
Module AguaLFrontAuxiliaryInvariant.
Record ExprAuxiliary lists graph m:Prop:={
 auxiliary_list_bound:UniverseListPoolBounded m;
 auxiliary_literal_bound:LiteralPoolBounded m;
 auxiliary_columns:UniverseListColumns m(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists);
 auxiliary_const_store:ConstExprStore graph m
}.
Theorem empty_expr_auxiliary m:EmptyConstructorStores m->ExprAuxiliary emptyUniverseListGraph emptyExprGraph m.
Proof.
 intro Empty;constructor.
 - exact(empty_universe_list_pool_bounded m Empty).
 - exact(empty_literal_pool_bounded m Empty).
 - exact(empty_universe_list_columns m Empty).
 - split;[exact(Empty CConst _ _ _ _ _ _)|split;apply column_empty].
Qed.
Theorem expr_auxiliary_frame lists graph m final:SevenAuxiliaryFrame m final->ExprAuxiliary lists graph m->ExprAuxiliary lists graph final.
Proof.
 intros Frame[Bounds Literals Lists Consts];constructor.
 - exact(auxiliary_list_bounds _ _ Frame Bounds).
 - exact(auxiliary_literals _ _ Frame Literals).
 - exact(auxiliary_list_columns _ _ _ _ _ Frame Lists).
 - exact(auxiliary_constants graph _ _ Frame Consts).
Qed.
End AguaLFrontAuxiliaryInvariant.
Print Assumptions AguaLFrontAuxiliaryInvariant.empty_expr_auxiliary.
Print Assumptions AguaLFrontAuxiliaryInvariant.expr_auxiliary_frame.
