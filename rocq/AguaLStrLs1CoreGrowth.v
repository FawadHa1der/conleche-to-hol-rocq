(** The actual str_ls1 call satisfies the upstream physical core contract:
    stack preservation, level/list counter growth, pool-prefix agreement,
    saved persistent top and pool mode. The capacity premise is derived
    from successful execution of the original source function. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaPoolAddress AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaExtraProtectedMemory AguaLFrontStringWriteFrame AguaLFrontUniverseListStoreFrame
 AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLCoreGrowth AguaLStrLs1Pool AguaLStrLs1Execution
 AguaLStrLs1Room AguaLInternLsCoreGrowth AguaCheckerSourceProgram AguaCheckerFrontUniverseListArena.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaPoolAddress AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaExtraProtectedMemory AguaLFrontStringWriteFrame AguaLFrontUniverseListStoreFrame
 AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLCoreGrowth AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1CoreGrowth.
Local Opaque U W add.

Lemma string_levels m final:StringWriteFrame m final->CoreLvlCnt m final.
Proof.
 intro Frame;constructor.
 - unfold scratchFlag;apply(string_frame_control _ _ Frame);discriminate.
 - intros x Member;unfold levelControls in Member.
   repeat destruct Member as[<-|Member];try contradiction;
   rewrite(string_frame_control _ _ Frame)by discriminate;reflexivity.
Qed.

Theorem appended m value:PoolOK m->PoolRoom m(poolTop m)(W 1)->
 poolTop(pushed m value)=add(poolTop m)(W 1)->CoreStackKept m(pushed m value).
Proof.
 intros Pool Room Top;pose proof(AguaLStrLs1Pool.frame m value)as Frame.
 pose proof(pool_room_small m(poolTop m)(W 1)(pool_ok_small m Pool)Room)as Capacity.
 apply stacks_exact.
 - unfold spineTop;apply(string_frame_control _ _ Frame);discriminate.
 - unfold binderTop;apply(string_frame_control _ _ Frame);discriminate.
 - apply(string_frame_arrays _ _ Frame);discriminate.
 - apply(string_frame_arrays _ _ Frame);discriminate.
 - constructor.
   + rewrite Top,pool_slice_add_unsigned by exact Capacity;pose proof(U_range(W 1));lia.
   + unfold poolCapacity;rewrite !(string_frame_sizes _ _ Frame);reflexivity.
   + exact(AguaLStrLs1Pool.prefix m value Pool).
   + exact(string_levels _ _ Frame).
   + exact(AguaLStrLs1Room.append_tier m value Pool Room Top).
   + unfold poolSavedTop,readWord;rewrite(string_frame_arrays _ _ Frame(tier0 62))by discriminate;reflexivity.
Qed.

Theorem loaded lists fuel s value values final:
 PoolOK(heap s)->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 CoreStackKept(heap s)(heap final).
Proof.
 intros Pool Bounds Store Run.
 pose proof(AguaLStrLs1Room.loaded fuel s value values final Run)as Room.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(universe_list_columns_pool_frame _ _ _ _ _(AguaLStrLs1Pool.frame(heap s)value)Prefix Bounds Store)as AfterStore.
 rewrite Heap;apply stack_trans with(middle:=pushed(heap s)value).
 - exact(appended(heap s)value Pool Room Top).
 - exact(AguaLInternLsCoreGrowth.loaded(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)
    k(ready(State(heap s)(localsInit[value])))(poolTop(heap s))(W 1)returned called AfterStore Call).
Qed.

Theorem mode lists fuel s value values final:
 PoolOK(heap s)->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 CoreModeOK(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 CoreModeOK(heap final).
Proof.
 intros Pool Bounds Store Mode Run;apply(mode_grew _ _ Mode).
 exact(stack_pool _ _(loaded lists fuel s value values final Pool Bounds Store Run)).
Qed.

Theorem high_frame fuel s value values final:
 PoolOK(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 (forall a,(64<=arr a)%nat->words(heap final)a=words(heap s)a) /\
 (forall i,i<>W 0->i<>W 40->i<>W 41->readWord(heap final)(tier0 1)i=readWord(heap s)(tier0 1)i) /\
 (forall a,bytes(heap final)a=bytes(heap s)a) /\
 (forall g,globals(heap final)g=globals(heap s)g) /\
 (forall a,List.length(words(heap final)a)=List.length(words(heap s)a)).
Proof.
 intros Pool Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(AguaLStrLs1Pool.frame(heap s)value)as Written.
 pose proof(checker_universe_list_storage_frame k "intern_ls"[poolTop(heap s);W 1]
  (ready(State(heap s)(localsInit[value])))returned called eq_refl Call)as Intern.
 rewrite Heap;split.
 - intros a High;rewrite(extra_frame_arrays _ _ _ _ _ _ Intern a).
   + apply(string_frame_arrays _ _ Written);[lia|intro E;subst a;cbn[arr tier0]in High;lia].
   + lia.
   + lia.
   + lia.
   + intro E;subst a;cbn[arr tier0]in High;lia.
 - split.
   + intros i Zero Forty FortyOne;rewrite(extra_frame_control _ _ _ _ _ _ Intern i)by assumption.
     exact(string_frame_control _ _ Written i Zero).
   + split;[intro a;rewrite(extra_frame_bytes _ _ _ _ _ _ Intern a);exact(string_frame_bytes _ _ Written a)|].
     split.
     * intro g;rewrite(extra_frame_globals _ _ _ _ _ _ Intern g);exact(string_frame_globals _ _ Written g).
     * intro a;rewrite(extra_frame_sizes _ _ _ _ _ _ Intern a);exact(string_frame_sizes _ _ Written a).
Qed.
End AguaLStrLs1CoreGrowth.
Print Assumptions AguaLStrLs1CoreGrowth.loaded.
Print Assumptions AguaLStrLs1CoreGrowth.mode.
Print Assumptions AguaLStrLs1CoreGrowth.high_frame.
