(** The metadata and typed input of actual singleton allocation are derived
    from its source execution and the incoming semantic level readback.
    No supplied metadata bit or new word-fit premise is used. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaLevelMetadataEquations
 AguaLArenaPoolReadback AguaLArenaUniverseListSyntax AguaLArenaUniverseListReadModel
 AguaLArenaUniverseListKeys AguaLUniverseListParamMeaning AguaLFrontStringStateFrame
 AguaLFrontUniverseListMemoryFrame AguaLStrLs1Pool AguaLStrLs1Execution
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerFrontUniverseListArena.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaLevelMetadataEquations
 AguaLArenaPoolReadback AguaLArenaUniverseListSyntax AguaLArenaUniverseListReadModel
 AguaLArenaUniverseListKeys AguaLUniverseListParamMeaning AguaLFrontStringStateFrame
 AguaLFrontUniverseListMemoryFrame AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1TypedMetadata.

Theorem after_names names levels fuel s value values final:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 NameLevelState names levels(heap final).
Proof.
 Local Opaque U W.
 intros Pool Bounds Names Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(string_shared_state_frame names levels(heap s)(pushed(heap s)value)
  (AguaLStrLs1Pool.frame(heap s)value)Prefix Bounds Names)as AppendedNames.
 pose proof(checker_intern_ls_constructor_frame k(ready(State(heap s)(localsInit[value])))
  (poolTop(heap s))(W 1)returned called Call)as Frame.
 rewrite Heap;exact(universe_list_extra_name_level_state names levels _ _ Frame AppendedNames).
Qed.

Theorem input_metadata names levels fuel s value values final nameFuel levelFuel level:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->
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
   pose proof(string_shared_state_frame names levels(heap s)(pushed(heap s)value)
    (AguaLStrLs1Pool.frame(heap s)value)Prefix Bounds Names)as AppendedNames.
   pose proof(memory_level_fuel_frame names levels(heap s)(pushed(heap s)value)nameFuel levelFuel nameFuel levelFuel
    (state_names _ _ _ Names)(state_names _ _ _ AppendedNames)(Nat.le_refl _)(Nat.le_refl _)value level Input)as AppendedInput.
   assert(Singleton:poolWords(pushed(heap s)value)(poolTop(heap s))(W 1)=[value]).
   { change([poolRead(pushed(heap s)value)(add(poolTop(heap s))(W 0))]=[value]);rewrite add_zero,Word;reflexivity. }
   assert(Read:readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName(pushed(heap s)value)nameFuel)levels levelFuel)
    (poolWords(pushed(heap s)value)(poolTop(heap s))(W 1))=Some[level]).
   { rewrite Singleton;cbn[readUniverseHandles];rewrite AppendedInput;reflexivity. }
   pose proof(source_pool names levels(pushed(heap s)value)nameFuel levelFuel(poolTop(heap s))(W 1)[level]
    AppendedNames Read)as Meaning.
   replace(listSyntaxHasParam[level])with(syntaxHasParam level)in Meaning.
   + exact Meaning.
   + unfold listSyntaxHasParam;cbn[existsb];destruct(syntaxHasParam level);reflexivity.
Qed.
End AguaLStrLs1TypedMetadata.
Print Assumptions AguaLStrLs1TypedMetadata.after_names.
Print Assumptions AguaLStrLs1TypedMetadata.input_metadata.
