(** Allocation bounds and complete old expression stores survive actual
    str_ls1. These are reusable input invariants for the next allocating
    guard call, derived from the original checker invocation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListGraph
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLFrontStrPutPool AguaLFrontUniverseListStoreFrame AguaLFrontUniverseListStateFrame
 AguaLFrontConstantLiteralFrame AguaLFrontConstantPrefixFrame AguaLFrontConstantSevenStores
 AguaLFrontTripleExprStores AguaLStrLs1Pool AguaLStrLs1Execution
 AguaCheckerSourceProgram AguaCheckerFrontUniverseListArena AguaCheckerFrontConstantLists.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListGraph
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLFrontStrPutPool AguaLFrontUniverseListStoreFrame AguaLFrontUniverseListStateFrame
 AguaLFrontConstantLiteralFrame AguaLFrontConstantPrefixFrame AguaLFrontConstantSevenStores
 AguaLFrontTripleExprStores AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1Bounds.
Local Opaque U W add.

Lemma unsigned_next m:PoolOK m->U(add(poolTop m)(W 1))=U(poolTop m)+1.
Proof.
 intro Pool;pose proof(pool_ok_top m Pool)as Bound;pose proof(U_range(poolTop m))as Range.
 rewrite add_unsigned;change((U(poolTop m)+1)mod 18446744073709551616=U(poolTop m)+1).
 apply Z.mod_small;lia.
Qed.

Theorem prefix_frame fuel s value values final:
 PoolOK(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 ConstantPrefixFrame(heap s)(heap final).
Proof.
 intros Pool Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 rewrite Heap;exists(pushed(heap s)value);split;[apply AguaLStrLs1Pool.frame|split;[exact Prefix|split]].
 - rewrite Top,unsigned_next by exact Pool;lia.
 - exact(checker_intern_ls_constructor_frame k(ready(State(heap s)(localsInit[value])))
    (poolTop(heap s))(W 1)returned called Call).
Qed.

Theorem loaded lists fuel s value values final:
 PoolOK(heap s)->NamePoolBounded(heap s)->LiteralPoolBounded(heap s)->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 NamePoolBounded(heap final) /\LiteralPoolBounded(heap final) /\UniverseListPoolBounded(heap final).
Proof.
 intros Pool Names Literals Lists Store Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(AguaLStrLs1Pool.frame(heap s)value)as Frame.
 assert(Next:U(poolTop(pushed(heap s)value))=U(poolTop(heap s))+1).
 { rewrite Top;exact(unsigned_next(heap s)Pool). }
 assert(Monotone:U(poolTop(heap s))<=U(poolTop(pushed(heap s)value)))by lia.
 pose proof(checker_intern_ls_constructor_frame k(ready(State(heap s)(localsInit[value])))
  (poolTop(heap s))(W 1)returned called Call)as Intern.
 rewrite Heap;split.
 - apply universe_list_extra_name_bounded with(m:=pushed(heap s)value);[exact Intern|].
   exact(string_write_pool_bounded _ _ Frame Monotone Names).
 - split.
   + apply universe_list_literal_bound with(m:=pushed(heap s)value);[exact Intern|].
     exact(literal_pool_bounded_string _ _ Frame Monotone Literals).
   + apply(checker_intern_ls_bounded lists k(ready(State(heap s)(localsInit[value])))
      (poolTop(heap s))(W 1)returned called).
     * exact(universe_list_columns_pool_frame _ _ _ _ _ Frame Prefix Lists Store).
     * exact(universe_list_pool_bounded_frame _ _ Frame Monotone Lists).
     * change(U(poolTop(heap s))+1<=U(poolTop(pushed(heap s)value)));lia.
     * exact Call.
Qed.

Theorem constructor_stores graph fuel s value values final:
 PoolOK(heap s)->TripleExprStores graph(heap s)->ConstExprStore graph(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 TripleExprStores graph(heap final) /\ConstExprStore graph(heap final).
Proof.
 intros Pool Triples Constants Run;pose proof(prefix_frame fuel s value values final Pool Run)as Frame.
 split;[exact(triple_stores_constant_prefix graph _ _ Frame Triples)|exact(constant_prefix_store graph _ _ Frame Constants)].
Qed.
End AguaLStrLs1Bounds.
Print Assumptions AguaLStrLs1Bounds.unsigned_next.
Print Assumptions AguaLStrLs1Bounds.prefix_frame.
Print Assumptions AguaLStrLs1Bounds.loaded.
Print Assumptions AguaLStrLs1Bounds.constructor_stores.
