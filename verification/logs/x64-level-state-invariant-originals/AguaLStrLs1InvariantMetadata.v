(** The metadata and typed input of actual singleton allocation are derived
    from its source execution and the incoming semantic level readback.
    No supplied metadata bit or new word-fit premise is used. The structural
    name/level invariant permits either scratch mode; no closed-only
    LevelConstructed premise is imposed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaLevelMetadataEquations
 AguaLArenaPoolReadback AguaLArenaUniverseListSyntax AguaLArenaUniverseListReadModel
 AguaLArenaUniverseListKeys AguaLUniverseListParamMeaning AguaLFrontStringStateFrame
 AguaLFrontUniverseListMemoryFrame AguaLStrLs1Pool AguaLStrLs1Execution
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerFrontUniverseListArena AguaCheckerLevelGraph.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaLevelMetadataEquations
 AguaLArenaPoolReadback AguaLArenaUniverseListSyntax AguaLArenaUniverseListReadModel
 AguaLArenaUniverseListKeys AguaLUniverseListParamMeaning AguaLFrontStringStateFrame
 AguaLFrontUniverseListMemoryFrame AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1InvariantMetadata.

Theorem after_names names levels fuel s value values final:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelInvariant names levels(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 NameLevelInvariant names levels(heap final).
Proof.
 Local Opaque U W.
 intros Pool Bounds Names Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(string_invariant_frame names levels(heap s)(pushed(heap s)value)
  (AguaLStrLs1Pool.frame(heap s)value)Prefix Bounds Names)as AppendedNames.
 pose proof(checker_intern_ls_constructor_frame k(ready(State(heap s)(localsInit[value])))
  (poolTop(heap s))(W 1)returned called Call)as Frame.
 rewrite Heap;exact(universe_list_invariant_frame names levels _ _ Frame AppendedNames).
Qed.

Theorem input_metadata names levels fuel s value values final nameFuel levelFuel level:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelInvariant names levels(heap s)->
 denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel value=Some level->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 lsWords[@decode LevelKind value]=[value] /\
 universeListParam AguaCheckerSourceData0000(pushed(heap s)value)(poolTop(heap s))(W 1)=
 boolWord(syntaxHasParam level).
Proof.
 Local Opaque U W.
 intros Pool Bounds Names Input Run;split.
 - change([encode(@decode LevelKind value)]=[value]).
   rewrite encode_decode;[reflexivity|exact(syntax_read_fit _ _ _ _ _ Input)].
 - destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
   as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
   pose proof(string_invariant_frame names levels(heap s)(pushed(heap s)value)
    (AguaLStrLs1Pool.frame(heap s)value)Prefix Bounds Names)as AppendedNames.
   pose proof(memory_level_fuel_frame names levels(heap s)(pushed(heap s)value)nameFuel levelFuel nameFuel levelFuel
    (invariant_names _ _ _ Names)(invariant_names _ _ _ AppendedNames)(Nat.le_refl _)(Nat.le_refl _)value level Input)as AppendedInput.
   assert(Singleton:poolWords(pushed(heap s)value)(poolTop(heap s))(W 1)=[value]).
   { change([poolRead(pushed(heap s)value)(add(poolTop(heap s))(W 0))]=[value]);rewrite add_zero,Word;reflexivity. }
   rewrite universe_list_param_words,checker_arena_tag_table_exact,Singleton.
   cbn[fold_left].
   rewrite(invariant_syntax_metadata names levels(pushed(heap s)value)levelFuel value level
    AppendedNames(denoteMemorySyntaxName(pushed(heap s)value)nameFuel)AppendedInput).
   destruct(syntaxHasParam level);reflexivity.
Qed.
End AguaLStrLs1InvariantMetadata.
Print Assumptions AguaLStrLs1InvariantMetadata.after_names.
Print Assumptions AguaLStrLs1InvariantMetadata.input_metadata.
