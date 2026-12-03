(** Original str_ls1 realizes the guarded singleton list-table operation.
    Its pool append, singleton input, successful capacity test and final
    table relation all follow from actual source execution. This remains a
    table projection, not the complete AState/CoreRef correspondence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaPoolReadback AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListCheckedModel
 AguaLFrontUniverseListStoreFrame AguaLStrLs1Pool AguaLStrLs1Execution
 AguaLInternLsCheckedOperation AguaCheckerSourceProgram AguaCheckerSourceData.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaPoolReadback AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListCheckedModel
 AguaLFrontUniverseListStoreFrame AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1CheckedOperation.

Theorem loaded on persistent scratch fuel s value values final:
 PoolOK(heap s)->UniverseListPoolBounded(heap s)->UniverseListColumns(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 exists result h persistent' scratch',values=[result] /\decode result=h /\
 universeListInternChecked[value]
  (universeListParam AguaCheckerSourceData0000(pushed(heap s)value)(poolTop(heap s))(W 1))
  on persistent scratch=Some(h,persistent',scratch') /\
 UniverseListColumns(heap final)on persistent' scratch'.
Proof.
 Local Opaque U W.
 intros Pool Bounds Store Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(universe_list_columns_pool_frame _ _ _ _ _(AguaLStrLs1Pool.frame(heap s)value)Prefix Bounds Store)as AppendedStore.
 destruct(AguaLInternLsCheckedOperation.loaded on persistent scratch k
  (ready(State(heap s)(localsInit[value])))(poolTop(heap s))(W 1)returned called AppendedStore Call)
 as(result & h & persistent' & scratch' & Returned & Decoded & Checked & After).
 assert(Singleton:poolWords(pushed(heap s)value)(poolTop(heap s))(W 1)=[value]).
 { change([poolRead(pushed(heap s)value)(add(poolTop(heap s))(W 0))]=[value]);rewrite add_zero,Word;reflexivity. }
 change(universeListInternChecked(poolWords(pushed(heap s)value)(poolTop(heap s))(W 1))
  (universeListParam AguaCheckerSourceData0000(pushed(heap s)value)(poolTop(heap s))(W 1))
  on persistent scratch=Some(h,persistent',scratch'))in Checked.
 rewrite Singleton in Checked;exists result,h,persistent',scratch'.
 split;[rewrite Values,Returned;reflexivity|split;[exact Decoded|split;[exact Checked|]]].
 rewrite Heap;exact After.
Qed.
End AguaLStrLs1CheckedOperation.
Print Assumptions AguaLStrLs1CheckedOperation.loaded.
