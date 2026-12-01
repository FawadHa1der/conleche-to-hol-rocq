(** Complete frontend state after reset retains every arena graph and pool,
    empties source bindings, and keeps the already reconstructed declarations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameLevelState
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontFullMemoryExprTable AguaLFrontExprTable
 AguaLFrontLevelTable AguaLFrontNameTable AguaLFrontDecodedIds AguaLFrontResetCode AguaLFrontResetCalls
 AguaLFrontResetTables AguaLFrontResetFrame AguaLFrontResetStores AguaLFrontResetPool AguaLFrontResetGraphs
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaNameLevelState
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontFullMemoryExprTable AguaLFrontExprTable
 AguaLFrontLevelTable AguaLFrontNameTable AguaLFrontDecodedIds AguaLFrontResetCode AguaLFrontResetCalls
 AguaLFrontResetTables AguaLFrontResetFrame AguaLFrontResetStores AguaLFrontResetPool AguaLFrontResetGraphs
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetState.
Definition clearedSourceState st:=mkStateD[][][](st_decls st).
Theorem reset_ten_source names levels lists graph persistent scratch m handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st->
 ResetSparseAccepted(frontResetPrefix m)->
 TenSourceState names levels lists graph persistent scratch(frontResetMemory m)[][][](clearedSourceState st).
Proof.
 intros[[Shared Pool NB LB UB Lists Observed Stores Constants Exprs Levels Names]Literals]Accepted.
 destruct Exprs as[nf[lf[ET ED]]];destruct Levels as[LevelStores[LT LD]];destruct Names as[NT ND].
 destruct(reset_source_tables m nameHandles levelHandles handles NT LT ET Accepted)as[NamesEmpty[LevelsEmpty ExprsEmpty]].
 pose proof(reset_name_level names levels m Shared)as SharedAfter.
 constructor;[constructor|apply reset_literal_graph;exact Literals].
 - exact SharedAfter.
 - apply reset_pool_ready;exact Pool.
 - apply reset_name_pool_bound;exact NB.
 - apply reset_literal_pool_bound;exact LB.
 - apply reset_universe_pool_bound;exact UB.
 - apply reset_universe_columns;exact Lists.
 - apply reset_expr_observed;exact Observed.
 - apply reset_triple_stores;exact Stores.
 - apply reset_constant_store;exact Constants.
 - exists 0%nat,0%nat;split;[exact ExprsEmpty|constructor].
 - split;[exact(state_levels _ _ _ SharedAfter)|split;[exact LevelsEmpty|constructor]].
 - split;[exact NamesEmpty|constructor].
Qed.
Theorem reset_parameter_ready m:ParamReady m->ParamReady(frontResetMemory m).
Proof. unfold ParamReady,ParamSmall;rewrite !reset_size,reset_read_array by discriminate;exact(fun Ready=>Ready). Qed.
Theorem reset_work_small m slot:WorkSmall m slot->WorkSmall(frontResetMemory m)slot.
Proof. unfold WorkSmall;rewrite reset_size;exact(fun Small=>Small). Qed.
Theorem reset_scratch_flag m:readWord(frontResetMemory m)(tier0 1)(W 1)=readWord m(tier0 1)(W 1).
Proof. apply reset_other_control;unfold ResetControl;simpl;intuition discriminate. Qed.
End AguaLFrontResetState.
Print Assumptions AguaLFrontResetState.reset_ten_source.
