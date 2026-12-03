(** Join the actual mutated constructor relation to the four other
    physical stores using the proved write footprint. The concrete target
    is exactly fst(lStoreIntern ...), including all untouched tables. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash
 AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
 AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores AguaLArenaLevelStoreObservation
 AguaLArenaColumnOtherStore AguaLArenaLevelGraph AguaLArenaLevelStores
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelOperations AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelInternTables AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLTypedLevelInternFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash
 AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
 AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores AguaLArenaLevelStoreObservation
 AguaLArenaColumnOtherStore AguaLArenaLevelGraph AguaLArenaLevelStores
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelOperations AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelInternTables AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLTypedLevelInternFrame.
Unset Implicit Arguments.
Module AguaLTypedLevelInternStores.

Theorem column_frame_zero c own m mf on p s :
 c<>CZero -> own<>1%nat -> 8%nat<>own -> 9%nat<>own ->
 ColumnConstructorFrame c own m mf ->
 NullaryStore unit word LevelKind(constructorSchema CZero)m on p s ->
 NullaryStore unit word LevelKind(constructorSchema CZero)mf on p s.
Proof.
 intros Different C R S[mid[Append Frame]]Before.
 eapply observed_nullary_store.
 - eapply(column_other_store_observation c CZero own mid mf);eassumption.
 - eapply protected_level_nullary;eassumption.
Qed.
Theorem column_frame_word c d own m mf on p s :
 c<>d -> own<>1%nat -> recordArray(constructorSchema d)<>own -> slotArray(constructorSchema d)<>own ->
 ColumnConstructorFrame c own m mf ->
 WordStore word LevelKind(constructorSchema d)fnvWord m on p s ->
 WordStore word LevelKind(constructorSchema d)fnvWord mf on p s.
Proof.
 intros Different C R S[mid[Append Frame]]Before.
 eapply observed_word_store.
 - eapply(column_other_store_observation c d own mid mf);eassumption.
 - eapply protected_word_store;eassumption.
Qed.
Theorem column_frame_word_column c d own col m mf on p s :
 c<>d -> own<>1%nat -> recordArray(constructorSchema d)<>own -> slotArray(constructorSchema d)<>own ->
 col<>own -> col<>1%nat -> col<>recordArray(constructorSchema c) -> col<>slotArray(constructorSchema c) ->
 ColumnConstructorFrame c own m mf ->
 WordColumnStore word LevelKind(constructorSchema d)col(W 0)(fun x=>x)fnvWord m on p s ->
 WordColumnStore word LevelKind(constructorSchema d)col(W 0)(fun x=>x)fnvWord mf on p s.
Proof.
 intros Different C R S CO CC CR CS[mid[Append Frame]]Before.
 eapply observed_word_column.
 - eapply(column_other_store_observation c d own mid mf);eassumption.
 - eapply(column_other_metadata c own col mid mf);eassumption.
 - eapply protected_word_column;eassumption.
Qed.
Theorem column_frame_packed_column c d own col m mf on p s :
 c<>d -> own<>1%nat -> recordArray(constructorSchema d)<>own -> slotArray(constructorSchema d)<>own ->
 col<>own -> col<>1%nat -> col<>recordArray(constructorSchema c) -> col<>slotArray(constructorSchema c) ->
 ColumnConstructorFrame c own m mf ->
 PackedColumnStore word LevelKind(constructorSchema d)col(W 0)(fun x=>x)fnvPair m on p s ->
 PackedColumnStore word LevelKind(constructorSchema d)col(W 0)(fun x=>x)fnvPair mf on p s.
Proof.
 intros Different C R S CO CC CR CS[mid[Append Frame]]Before.
 eapply observed_packed_column.
 - eapply(column_other_store_observation c d own mid mf);eassumption.
 - eapply(column_other_metadata c own col mid mf);eassumption.
 - eapply protected_packed_column;eassumption.
Qed.

Definition TypedLevelOwn (v:LNodeView)(st:LStore)m :=
 let g:=lStoreGraph st in match v with
 |LZeroView=>NullaryStore unit word LevelKind(constructorSchema CZero)m(lScratchOn st)
   (zeroRows(persistentLevels g))(zeroRows(scratchLevels g))
 |LSuccView _=>WordColumnStore word LevelKind(constructorSchema CSucc)55(W 0)(fun x=>x)fnvWord m(lScratchOn st)
   (succRows(persistentLevels g))(succRows(scratchLevels g))
 |LMaxView _ _=>PackedColumnStore word LevelKind(constructorSchema CMax)56(W 0)(fun x=>x)fnvPair m(lScratchOn st)
   (maxRows(persistentLevels g))(maxRows(scratchLevels g))
 |LIMaxView _ _=>PackedColumnStore word LevelKind(constructorSchema CIMax)57(W 0)(fun x=>x)fnvPair m(lScratchOn st)
   (imaxRows(persistentLevels g))(imaxRows(scratchLevels g))
 |LParamView _=>WordStore word LevelKind(constructorSchema CParam)fnvWord m(lScratchOn st)
   (paramRows(persistentLevels g))(paramRows(scratchLevels g)) end.
Theorem typed_own_before st m v : LevelStores(lStoreGraph st)m -> TypedLevelOwn v st m.
Proof. intros[Z[S[M[I P]]]];destruct v;assumption. Qed.

Theorem param_join_typed_stores hashes st n m mf :
 LevelStores(lStoreGraph st)m -> ConstructorFrame CParam m mf ->
 TypedLevelOwn(LParamView n)(fst(lStoreIntern hashes st(LParamView n)))mf ->
 LevelStores(lStoreGraph(fst(lStoreIntern hashes st(LParamView n))))mf.
Proof.
 intros[Zero[Succ[Max[IMax Param]]]]Frame Own.
 pose proof(protected_level_nullary CParam m mf _ _ _ ltac:(discriminate) Frame Zero)as ZeroAfter.
 pose proof(protected_word_column word LevelKind CParam CSucc 55(W 0)(fun x=>x)fnvWord m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Succ)as SuccAfter.
 pose proof(protected_packed_column word LevelKind CParam CMax 56(W 0)(fun x=>x)fnvPair m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Max)as MaxAfter.
 pose proof(protected_packed_column word LevelKind CParam CIMax 57(W 0)(fun x=>x)fnvPair m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame IMax)as IMaxAfter.
 cbn[lStoreGraph levelScratchOpen persistentLevels scratchLevels]in ZeroAfter,SuccAfter,MaxAfter,IMaxAfter.
 rewrite l_intern_find_equation in Own |- *.
 destruct(lStoreFind st(LParamView n));cbn[fst]in Own|-*.
 - exact (conj ZeroAfter(conj SuccAfter(conj MaxAfter(conj IMaxAfter Own)))).
 - unfold lStoreAppend in Own|-*;destruct(lScratchOn st)eqn:Mode;
   exact (conj ZeroAfter(conj SuccAfter(conj MaxAfter(conj IMaxAfter Own)))).
Qed.

Theorem succ_join_typed_stores hashes st u m mf :
 LevelStores(lStoreGraph st)m -> ColumnConstructorFrame CSucc 55 m mf ->
 TypedLevelOwn(LSuccView u)(fst(lStoreIntern hashes st(LSuccView u)))mf ->
 LevelStores(lStoreGraph(fst(lStoreIntern hashes st(LSuccView u))))mf.
Proof.
 intros[Zero[Succ[Max[IMax Param]]]]Frame Own.
 pose proof(column_frame_zero CSucc 55 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Zero)as ZeroAfter.
 pose proof(column_frame_packed_column CSucc CMax 55 56 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Max)as MaxAfter.
 pose proof(column_frame_packed_column CSucc CIMax 55 57 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame IMax)as IMaxAfter.
 pose proof(column_frame_word CSucc CParam 55 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Param)as ParamAfter.
 cbn[lStoreGraph levelScratchOpen persistentLevels scratchLevels]in ZeroAfter,MaxAfter,IMaxAfter,ParamAfter.
 rewrite l_intern_find_equation in Own |- *.
 destruct(lStoreFind st(LSuccView u));cbn[fst]in Own|-*.
 - exact (conj ZeroAfter(conj Own(conj MaxAfter(conj IMaxAfter ParamAfter)))).
 - unfold lStoreAppend in Own|-*;destruct(lScratchOn st)eqn:Mode;
   exact (conj ZeroAfter(conj Own(conj MaxAfter(conj IMaxAfter ParamAfter)))).
Qed.

Theorem max_join_typed_stores hashes st u v m mf :
 LevelStores(lStoreGraph st)m -> ColumnConstructorFrame CMax 56 m mf ->
 TypedLevelOwn(LMaxView u v)(fst(lStoreIntern hashes st(LMaxView u v)))mf ->
 LevelStores(lStoreGraph(fst(lStoreIntern hashes st(LMaxView u v))))mf.
Proof.
 intros[Zero[Succ[Max[IMax Param]]]]Frame Own.
 pose proof(column_frame_zero CMax 56 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Zero)as ZeroAfter.
 pose proof(column_frame_word_column CMax CSucc 56 55 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Succ)as SuccAfter.
 pose proof(column_frame_packed_column CMax CIMax 56 57 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame IMax)as IMaxAfter.
 pose proof(column_frame_word CMax CParam 56 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Param)as ParamAfter.
 cbn[lStoreGraph levelScratchOpen persistentLevels scratchLevels]in ZeroAfter,SuccAfter,IMaxAfter,ParamAfter.
 rewrite l_intern_find_equation in Own |- *.
 destruct(lStoreFind st(LMaxView u v));cbn[fst]in Own|-*.
 - exact (conj ZeroAfter(conj SuccAfter(conj Own(conj IMaxAfter ParamAfter)))).
 - unfold lStoreAppend in Own|-*;destruct(lScratchOn st)eqn:Mode;
   exact (conj ZeroAfter(conj SuccAfter(conj Own(conj IMaxAfter ParamAfter)))).
Qed.

Theorem imax_join_typed_stores hashes st u v m mf :
 LevelStores(lStoreGraph st)m -> ColumnConstructorFrame CIMax 57 m mf ->
 TypedLevelOwn(LIMaxView u v)(fst(lStoreIntern hashes st(LIMaxView u v)))mf ->
 LevelStores(lStoreGraph(fst(lStoreIntern hashes st(LIMaxView u v))))mf.
Proof.
 intros[Zero[Succ[Max[IMax Param]]]]Frame Own.
 pose proof(column_frame_zero CIMax 57 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Zero)as ZeroAfter.
 pose proof(column_frame_word_column CIMax CSucc 57 55 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Succ)as SuccAfter.
 pose proof(column_frame_packed_column CIMax CMax 57 56 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Max)as MaxAfter.
 pose proof(column_frame_word CIMax CParam 57 m mf _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Param)as ParamAfter.
 cbn[lStoreGraph levelScratchOpen persistentLevels scratchLevels]in ZeroAfter,SuccAfter,MaxAfter,ParamAfter.
 rewrite l_intern_find_equation in Own |- *.
 destruct(lStoreFind st(LIMaxView u v));cbn[fst]in Own|-*.
 - exact (conj ZeroAfter(conj SuccAfter(conj MaxAfter(conj Own ParamAfter)))).
 - unfold lStoreAppend in Own|-*;destruct(lScratchOn st)eqn:Mode;
   exact (conj ZeroAfter(conj SuccAfter(conj MaxAfter(conj Own ParamAfter)))).
Qed.

End AguaLTypedLevelInternStores.
Print Assumptions AguaLTypedLevelInternStores.param_join_typed_stores.
Print Assumptions AguaLTypedLevelInternStores.succ_join_typed_stores.
Print Assumptions AguaLTypedLevelInternStores.max_join_typed_stores.
Print Assumptions AguaLTypedLevelInternStores.imax_join_typed_stores.
