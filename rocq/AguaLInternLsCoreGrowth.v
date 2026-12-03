(** The real universe-list interner grows the two list counters, preserves
    every other level counter, and satisfies the upstream core stack/pool
    growth contract. Counter monotonicity follows from its actual intern
    model and complete stores, not from an assumed post-state bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaTable AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaExtraProtectedMemory AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore AguaLArenaUniverseListRecord
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListInternModel
 AguaLFrontUniverseListStateFrame AguaLCoreGrowth AguaCheckerSourceProgram AguaCheckerSourceData
 AguaCheckerFrontUniverseListIntern AguaCheckerFrontUniverseListArena.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaTable AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaExtraProtectedMemory
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListRecord AguaLArenaUniverseListReadModel
 AguaLArenaUniverseListInternModel AguaLFrontUniverseListStateFrame AguaLCoreGrowth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInternLsCoreGrowth.
Local Opaque U W.

Lemma model_lengths key dd on persistent scratch:
 let '(_,persistent',scratch'):=universeListInternModel key dd on persistent scratch in
 (List.length(nodes persistent)<=List.length(nodes persistent'))%nat /\
 (List.length(nodes scratch)<=List.length(nodes scratch'))%nat.
Proof.
 unfold universeListInternModel;destruct(find universeListEq persistent key);[split;lia|].
 destruct on;[destruct(find universeListEq scratch key)|];cbn[push nodes];rewrite ?app_length;cbn[List.length];split;lia.
Qed.

Lemma column_counts m on persistent scratch:UniverseListColumns m on persistent scratch->
 U(readWord m(tier0 1)(W 40))=Z.of_nat(List.length(nodes persistent)) /\
 U(readWord m(tier0 1)(W 41))=Z.of_nat(List.length(nodes scratch)).
Proof.
 intro Store;destruct(universe_list_store_observed(UniverseListGraph persistent scratch on)m(proj1 Store))as[_[P S]].
 split;[exact(universe_list_count _ _ _ P)|exact(universe_list_count _ _ _ S)].
Qed.

Theorem list_counts on persistent scratch fuel s offset length values final:
 UniverseListColumns(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 U(readWord(heap s)(tier0 1)(W 40))<=U(readWord(heap final)(tier0 1)(W 40)) /\
 U(readWord(heap s)(tier0 1)(W 41))<=U(readWord(heap final)(tier0 1)(W 41)).
Proof.
 intros Store Run.
 destruct(checker_intern_ls_storage fuel s offset length on persistent scratch values final Store Run)
 as[Locals[value[Values Model]]].
 pose proof(model_lengths(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length)on persistent scratch)as Lengths.
 destruct(universeListInternModel(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length)on persistent scratch)as[[handle persistent']scratch'].
 destruct Model as[Decoded After];destruct Lengths as[PL SL].
 destruct(column_counts _ _ _ _ Store)as[P S];destruct(column_counts _ _ _ _ After)as[P' S'];split;lia.
Qed.

Theorem levels on persistent scratch fuel s offset length values final:
 UniverseListColumns(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 CoreLvlCnt(heap s)(heap final).
Proof.
 intros Store Run;pose proof(checker_intern_ls_constructor_frame fuel s offset length values final Run)as Frame.
 destruct(list_counts on persistent scratch fuel s offset length values final Store Run)as[P S];constructor.
 - unfold scratchFlag;apply(extra_control _ _ _ _ Frame);discriminate.
 - intros x Member;unfold levelControls in Member.
   repeat destruct Member as[<-|Member];try contradiction;try exact P;try exact S;
   rewrite(extra_control _ _ _ _ Frame)by discriminate;reflexivity.
Qed.

Theorem loaded on persistent scratch fuel s offset length values final:
 UniverseListColumns(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 CoreStackKept(heap s)(heap final).
Proof.
 intros Store Run.
 pose proof(checker_universe_list_storage_frame fuel "intern_ls"[offset;length]s values final eq_refl Run)as Storage.
 pose proof(checker_intern_ls_constructor_frame fuel s offset length values final Run)as Frame.
 pose proof(universe_list_extra_top _ _ Frame)as Top.
 apply stacks_exact.
 - unfold spineTop;apply(extra_control _ _ _ _ Frame);discriminate.
 - unfold binderTop;apply(extra_control _ _ _ _ Frame);discriminate.
 - apply(extra_arrays _ _ _ _ Frame);discriminate.
 - apply(extra_arrays _ _ _ _ Frame);discriminate.
 - constructor.
   + rewrite Top;reflexivity.
   + unfold poolCapacity;rewrite !(extra_frame_sizes _ _ _ _ _ _ Storage);reflexivity.
   + intros address Before;apply extra_pool_read with(c:=CLevels)(col:=58%nat);[discriminate|exact Frame].
   + exact(levels on persistent scratch fuel s offset length values final Store Run).
   + rewrite Top;lia.
   + unfold poolSavedTop,readWord;rewrite(extra_arrays _ _ _ _ Frame(tier0 62))by discriminate;reflexivity.
Qed.
End AguaLInternLsCoreGrowth.
Print Assumptions AguaLInternLsCoreGrowth.list_counts.
Print Assumptions AguaLInternLsCoreGrowth.loaded.
