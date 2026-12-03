(** Nullary physical stores imply that a miss has zero rows. Consequently
    the source checked interner has capacity without a supplied capacity
    oracle. Exact model equations retain the actual typed derived data.
    These lemmas do not assume any post-memory relation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaTableMap AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaNullaryAppend
 AguaLArenaNullaryInternModel AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaLevelStores
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedLevelOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedLevelInternTables
 AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern AguaLArenaTypedInternProjection.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaTableMap AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaNullaryAppend
 AguaLArenaNullaryInternModel AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaLevelStores
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedLevelOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedLevelInternTables
 AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern AguaLArenaTypedInternProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedInternProjectionNullary.

Lemma nullary_miss_size D k schema m tr tb :
 NullaryTier unit D k schema m tr tb -> find(fun _ _:unit=>true)tb tt=None ->
 List.length(nodes tb)=0%nat.
Proof.
 intros Rel Miss;pose proof(proj1 Rel)as Count.
 pose proof(nullary_missing_count unit D k schema m tr tb tt
  (fun x=>match x with tt=>eq_refl end)Rel Miss)as Zero.
 rewrite Zero,U_W in Count;cbn in Count;lia.
Qed.

Lemma n_anon_tier_miss_size st m (scratch:bool) : NameStores(nStoreGraph st)m ->
 nTableFind(if scratch then nScr st else nPers st)NAnonymous=None ->
 nTableSizeOf(if scratch then nScr st else nPers st)NAnonymous=0%nat.
Proof.
 intros[_[Anon _]]Miss;destruct Anon as[_[_[P[S _]]]].
 change(NullaryTier unit word NameKind(constructorSchema CAnon)m(W 0)
  (nameTableWords unit unit(fun x=>x)(nAnons(nPers st))))in P.
 change(NullaryTier unit word NameKind(constructorSchema CAnon)m(W 1)
  (nameTableWords unit unit(fun x=>x)(nAnons(nScr st))))in S.
 rewrite anonymous_table_projection in P,S;destruct scratch;cbn[nTableFind nTableSizeOf]in *;
 eapply nullary_miss_size;eassumption.
Qed.
Lemma l_zero_tier_miss_size st m (scratch:bool) : LevelStores(lStoreGraph st)m ->
 lTableFind(if scratch then lScr st else lPers st)LZeroView=None ->
 lTableSizeOf(if scratch then lScr st else lPers st)LZeroView=0%nat.
Proof.
 intros[Zero _]Miss;destruct Zero as[_[_[P[S _]]]].
 destruct scratch;cbn in Miss.
 - change(NullaryTier unit word LevelKind(constructorSchema CZero)m(W 1)
    (levelTableWords unit unit(fun x=>x)(lZeros(lScr st))))in S.
   assert(Find:find(fun _ _:unit=>true)(levelTableWords unit unit(fun x=>x)(lZeros(lScr st)))tt=None).
   { exact(eq_trans(level_find_projection(lScr st)LZeroView)Miss). }
   pose proof(nullary_miss_size word LevelKind(constructorSchema CZero)m(W 1)_ S Find)as Size.
   unfold levelTableWords,tableMap in Size;cbn[nodes]in Size;rewrite map_length in Size;exact Size.
 - change(NullaryTier unit word LevelKind(constructorSchema CZero)m(W 0)
    (levelTableWords unit unit(fun x=>x)(lZeros(lPers st))))in P.
   assert(Find:find(fun _ _:unit=>true)(levelTableWords unit unit(fun x=>x)(lZeros(lPers st)))tt=None).
   { exact(eq_trans(level_find_projection(lPers st)LZeroView)Miss). }
   pose proof(nullary_miss_size word LevelKind(constructorSchema CZero)m(W 0)_ P Find)as Size.
   unfold levelTableWords,tableMap in Size;cbn[nodes]in Size;rewrite map_length in Size;exact Size.
Qed.

Theorem n_anon_capacity st m : NameStores(nStoreGraph st)m -> NInternCapacity st NAnonymous.
Proof.
 intros Stores Miss;unfold nStoreFind in Miss.
 destruct(nTableFind(nPers st)NAnonymous)eqn:P;[discriminate|].
 unfold nStoreCapOK,nSelected;destruct(nScratchOn st)eqn:On.
 - rewrite(n_anon_tier_miss_size st m true Stores Miss);unfold nameIndexCap;cbn;lia.
 - rewrite(n_anon_tier_miss_size st m false Stores P);unfold nameIndexCap;cbn;lia.
Qed.
Theorem l_zero_capacity st m : LevelStores(lStoreGraph st)m -> LInternCapacity st LZeroView.
Proof.
 intros Stores Miss;unfold lStoreFind in Miss.
 destruct(lTableFind(lPers st)LZeroView)eqn:P;[discriminate|].
 unfold lStoreCapOK,lSelected;destruct(lScratchOn st)eqn:On.
 - rewrite(l_zero_tier_miss_size st m true Stores Miss);unfold levelIndexCap;cbn;lia.
 - rewrite(l_zero_tier_miss_size st m false Stores P);unfold levelIndexCap;cbn;lia.
Qed.
Theorem n_checked_of_capacity hashes st v : NInternCapacity st v ->
 nStoreInternChecked hashes st v=Some(snd(nStoreIntern hashes st v),fst(nStoreIntern hashes st v)).
Proof.
 intro Cap;unfold nStoreInternChecked;rewrite !n_intern_find_equation.
 destruct(nStoreFind st v)eqn:Find;[reflexivity|].
 assert(Room:(Z.of_nat(nTableSizeOf(nSelected st)v)<?nameIndexCap)=true)
  by(apply Z.ltb_lt;exact(Cap Find)).
 rewrite Room;reflexivity.
Qed.
Theorem l_checked_of_capacity hashes st v : LInternCapacity st v ->
 lStoreInternChecked hashes st v=Some(snd(lStoreIntern hashes st v),fst(lStoreIntern hashes st v)).
Proof.
 intro Cap;unfold lStoreInternChecked;rewrite !l_intern_find_equation.
 destruct(lStoreFind st v)eqn:Find;[reflexivity|].
 assert(Room:(Z.of_nat(lTableSizeOf(lSelected st)v)<?levelIndexCap)=true)
  by(apply Z.ltb_lt;exact(Cap Find)).
 rewrite Room;reflexivity.
Qed.

Theorem n_anon_model hashes st m : NameStores(nStoreGraph st)m ->
 nullaryInternModel unit word NameKind(constructorSchema CAnon)tt
  (nStoreDerOfView hashes st NAnonymous)(nScratchOn st)
  (anonRows(persistentNames(nStoreGraph st)))(anonRows(scratchNames(nStoreGraph st)))=
 (snd(nStoreIntern hashes st NAnonymous),
  anonRows(persistentNames(nStoreGraph(fst(nStoreIntern hashes st NAnonymous)))),
  anonRows(scratchNames(nStoreGraph(fst(nStoreIntern hashes st NAnonymous))))).
Proof.
 intro Stores;unfold nullaryInternModel,nStoreIntern.
 cbn[nStoreGraph persistentNames scratchNames nTablesWords anonRows nTableFind].
 rewrite !anonymous_table_projection.
 destruct(find(fun _ _:unit=>true)(nAnons(nPers st))tt)eqn:P.
 { cbn[fst snd nStoreGraph persistentNames scratchNames nTablesWords anonRows];
   try rewrite !anonymous_table_projection;reflexivity. }
 destruct(nScratchOn st)eqn:On.
 - destruct(find(fun _ _:unit=>true)(nAnons(nScr st))tt)eqn:S.
   { cbn[fst snd nStoreGraph persistentNames scratchNames nTablesWords anonRows];
     try rewrite !anonymous_table_projection;reflexivity. }
   pose proof(n_anon_tier_miss_size st m true Stores S)as Size.
   cbn[nStoreAppend nPers nScr nScratchOn nStoreGraph persistentNames scratchNames
    nTablesWords anonRows nTablePush nAnons fst snd].
   rewrite On;try rewrite !anonymous_table_projection.
   unfold nStoreFresh,nSelected,nFreshHandle;rewrite On.
   change(nTableSizeOf(nScr st)NAnonymous=0%nat)in Size;rewrite Size;reflexivity.
 - pose proof(n_anon_tier_miss_size st m false Stores P)as Size.
   cbn[nStoreAppend nPers nScr nScratchOn nStoreGraph persistentNames scratchNames
    nTablesWords anonRows nTablePush nAnons fst snd].
   rewrite On;try rewrite !anonymous_table_projection.
   unfold nStoreFresh,nSelected,nFreshHandle;rewrite On.
   change(nTableSizeOf(nPers st)NAnonymous=0%nat)in Size;rewrite Size;reflexivity.
Qed.

Lemma level_zero_push_map tb d h :
 levelTableWords unit unit(fun x=>x)(push(fun _ _:unit=>true)tb tt d h)=
 push(fun _ _:unit=>true)(levelTableWords unit unit(fun x=>x)tb)tt(hpWord d)h.
Proof. unfold levelTableWords;apply table_map_push;reflexivity. Qed.
Theorem l_zero_model hashes st m : LevelStores(lStoreGraph st)m ->
 nullaryInternModel unit word LevelKind(constructorSchema CZero)tt
  (hpWord(lStoreDerOfView hashes st LZeroView))(lScratchOn st)
  (zeroRows(persistentLevels(lStoreGraph st)))(zeroRows(scratchLevels(lStoreGraph st)))=
 (snd(lStoreIntern hashes st LZeroView),
  zeroRows(persistentLevels(lStoreGraph(fst(lStoreIntern hashes st LZeroView)))),
  zeroRows(scratchLevels(lStoreGraph(fst(lStoreIntern hashes st LZeroView))))).
Proof.
 intro Stores;unfold nullaryInternModel,lStoreIntern.
 cbn[lStoreGraph persistentLevels scratchLevels lTablesWords zeroRows lTableFind].
 pose proof(level_find_projection(lPers st)LZeroView)as FP.
 pose proof(level_find_projection(lScr st)LZeroView)as FS.
 cbn[levelRowsFind lTablesWords lNodeWords lTableFind zeroRows]in FP,FS.
 rewrite FP,FS.
 destruct(find(fun _ _:unit=>true)(lZeros(lPers st))tt)eqn:P;[reflexivity|].
 destruct(lScratchOn st)eqn:On.
 - destruct(find(fun _ _:unit=>true)(lZeros(lScr st))tt)eqn:S;[reflexivity|].
   pose proof(l_zero_tier_miss_size st m true Stores S)as Size.
   cbn[lStoreAppend lPers lScr lScratchOn lStoreGraph persistentLevels scratchLevels
    lTablesWords zeroRows lTablePush lZeros fst snd].
   rewrite On;cbn[lPers lScr lScratchOn lStoreGraph persistentLevels scratchLevels
    lTablesWords zeroRows lTablePush lZeros fst snd];rewrite level_zero_push_map.
   unfold lStoreFresh,lSelected,lFreshHandle;rewrite On.
   change(lTableSizeOf(lScr st)LZeroView=0%nat)in Size;rewrite Size;reflexivity.
 - pose proof(l_zero_tier_miss_size st m false Stores P)as Size.
   cbn[lStoreAppend lPers lScr lScratchOn lStoreGraph persistentLevels scratchLevels
    lTablesWords zeroRows lTablePush lZeros fst snd].
   rewrite On;cbn[lPers lScr lScratchOn lStoreGraph persistentLevels scratchLevels
    lTablesWords zeroRows lTablePush lZeros fst snd];rewrite level_zero_push_map.
   unfold lStoreFresh,lSelected,lFreshHandle;rewrite On.
   change(lTableSizeOf(lPers st)LZeroView=0%nat)in Size;rewrite Size;reflexivity.
Qed.

Theorem n_anon_other_fields hashes st : let st':=fst(nStoreIntern hashes st NAnonymous)in
 nScratchOn st'=nScratchOn st /\ nStrs(nPers st')=nStrs(nPers st) /\
 nNums(nPers st')=nNums(nPers st) /\ nStrs(nScr st')=nStrs(nScr st) /\ nNums(nScr st')=nNums(nScr st).
Proof.
 rewrite n_intern_find_equation;destruct(nStoreFind st NAnonymous);cbn[fst];
 [repeat split;reflexivity|];unfold nStoreAppend;destruct(nScratchOn st);repeat split;reflexivity.
Qed.
Theorem l_zero_other_fields hashes st : let st':=fst(lStoreIntern hashes st LZeroView)in
 lNames st'=lNames st /\ lScratchOn st'=lScratchOn st /\
 lSuccs(lPers st')=lSuccs(lPers st) /\ lMaxs(lPers st')=lMaxs(lPers st) /\
 lIMaxs(lPers st')=lIMaxs(lPers st) /\ lParams(lPers st')=lParams(lPers st) /\
 lSuccs(lScr st')=lSuccs(lScr st) /\ lMaxs(lScr st')=lMaxs(lScr st) /\
 lIMaxs(lScr st')=lIMaxs(lScr st) /\ lParams(lScr st')=lParams(lScr st).
Proof.
 rewrite l_intern_find_equation;destruct(lStoreFind st LZeroView);cbn[fst];
 [repeat split;reflexivity|];unfold lStoreAppend;destruct(lScratchOn st);repeat split;reflexivity.
Qed.
Theorem n_anon_numbers_fit hashes st : NStoreNumbersFit st ->
 NStoreNumbersFit(fst(nStoreIntern hashes st NAnonymous)).
Proof.
 intros[P S];destruct(n_anon_other_fields hashes st)as[Mode[SP[NP[SS NS]]]].
 split;unfold NTableNumbersFit;[rewrite NP;exact P|rewrite NS;exact S].
Qed.

End AguaLArenaTypedInternProjectionNullary.
Print Assumptions AguaLArenaTypedInternProjectionNullary.n_anon_capacity.
Print Assumptions AguaLArenaTypedInternProjectionNullary.l_zero_capacity.
Print Assumptions AguaLArenaTypedInternProjectionNullary.n_anon_model.
Print Assumptions AguaLArenaTypedInternProjectionNullary.l_zero_model.
