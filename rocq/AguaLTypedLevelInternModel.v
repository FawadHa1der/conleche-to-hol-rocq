(** Exact model projection, retaining both tiers, every ordered table and
    full concrete LDer in the typed store. Capacity is conditional on an
    actual miss; actual outcomes discharge it in InternCapacity. Physical
    hashes and source mixHash are separate throughout. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPairFind AguaLArenaWordInternModel AguaLArenaPairLevelInternModel
 AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedLevelOperations AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelInternTables AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLArenaTypedInternProjection.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPairFind AguaLArenaWordInternModel AguaLArenaPairLevelInternModel
 AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedLevelOperations AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelInternTables AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLArenaTypedInternProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedLevelInternModel.

Definition projectedInternModel st v dd : handle LevelKind*levelGraph :=
 let graph:=lStoreGraph st in
 match levelRowsFind(persistentLevels graph)(lNodeWords v) with
 |Some h=>(h,graph)
 |None=>if lScratchOn st then
   match levelRowsFind(scratchLevels graph)(lNodeWords v) with
   |Some h=>(h,graph)
   |None=>let h:=decode(makeHandle(constructorSchema(levelViewConstructor v))(W 1)
       (W(Z.of_nat(levelRowsSize(scratchLevels graph)(lNodeWords v)))))in
     (h,appendLevelGraph graph true(lNodeWords v)dd h)
   end
   else let h:=decode(makeHandle(constructorSchema(levelViewConstructor v))(W 0)
       (W(Z.of_nat(levelRowsSize(persistentLevels graph)(lNodeWords v)))))in
     (h,appendLevelGraph graph false(lNodeWords v)dd h)
 end.

Theorem projected_intern_model hashes st v : LInternCapacity st v ->
 projectedInternModel st v(hpWord(lStoreDerOfView hashes st v))=
 (snd(lStoreIntern hashes st v),lStoreGraph(fst(lStoreIntern hashes st v))).
Proof.
 intro Cap;unfold projectedInternModel,lStoreIntern.
 cbn[lStoreGraph persistentLevels scratchLevels].
 rewrite !level_find_projection,!level_size_projection.
 destruct(lTableFind(lPers st)v)eqn:P;[reflexivity|].
 destruct(lScratchOn st)eqn:On.
 - destruct(lTableFind(lScr st)v)eqn:S;[reflexivity|].
   assert(Miss:lStoreFind st v=None)by(unfold lStoreFind;rewrite P,On,S;reflexivity).
   pose proof(Cap Miss)as Room;unfold lStoreCapOK,lSelected in Room;rewrite On in Room.
   assert(Fresh:decode(makeHandle(constructorSchema(levelViewConstructor v))(W 1)
     (W(Z.of_nat(lTableSizeOf(lScr st)v))))=lFreshHandle(lScr st)v(HW 1)).
   { exact(level_fresh_projection(lScr st)v(HW 1)ltac:(change(0<=1<2);lia)Room). }
   rewrite Fresh;cbn[fst snd];unfold lStoreAppend,lStoreFresh,lSelected;rewrite On.
   cbn[lStoreGraph lPers lScr lScratchOn appendLevelGraph persistentLevels scratchLevels].
   unfold lStoreGraph;cbn[lPers lScr lScratchOn levelScratchOpen].
   rewrite level_push_projection,On;reflexivity.
 - assert(Miss:lStoreFind st v=None)by(unfold lStoreFind;rewrite P,On;reflexivity).
   pose proof(Cap Miss)as Room;unfold lStoreCapOK,lSelected in Room;rewrite On in Room.
   assert(Fresh:decode(makeHandle(constructorSchema(levelViewConstructor v))(W 0)
     (W(Z.of_nat(lTableSizeOf(lPers st)v))))=lFreshHandle(lPers st)v(HW 0)).
   { exact(level_fresh_projection(lPers st)v(HW 0)ltac:(change(0<=0<2);lia)Room). }
   rewrite Fresh;cbn[fst snd];unfold lStoreAppend,lStoreFresh,lSelected;rewrite On.
   cbn[lStoreGraph lPers lScr lScratchOn appendLevelGraph persistentLevels scratchLevels].
   unfold lStoreGraph;cbn[lPers lScr lScratchOn levelScratchOpen].
   rewrite level_push_projection,On;reflexivity.
Qed.

Lemma param_model_graph st n dd :
 wordInternModel word LevelKind(constructorSchema CParam)(encode n)dd(lScratchOn st)
  (paramRows(lTablesWords(lPers st)))(paramRows(lTablesWords(lScr st)))=
 let '(h,g):=projectedInternModel st(LParamView n)dd in
 (h,paramRows(persistentLevels g),paramRows(scratchLevels g)).
Proof.
 unfold wordInternModel,projectedInternModel.
 cbn[lNodeWords levelViewConstructor lStoreGraph persistentLevels scratchLevels levelRowsFind levelRowsSize].
 destruct(find eqb(paramRows(lTablesWords(lPers st)))(encode n));[reflexivity|].
 destruct(lScratchOn st);[destruct(find eqb(paramRows(lTablesWords(lScr st)))(encode n))|];reflexivity.
Qed.
Theorem param_intern_model_projection hashes st n : LInternCapacity st(LParamView n) ->
 wordInternModel word LevelKind(constructorSchema CParam)(encode n)(hpWord(lStoreDerOfView hashes st(LParamView n)))
  (lScratchOn st)(paramRows(lTablesWords(lPers st)))(paramRows(lTablesWords(lScr st)))=
 (snd(lStoreIntern hashes st(LParamView n)),
  paramRows(persistentLevels(lStoreGraph(fst(lStoreIntern hashes st(LParamView n))))),
  paramRows(scratchLevels(lStoreGraph(fst(lStoreIntern hashes st(LParamView n)))))).
Proof.
 intro Cap;rewrite param_model_graph,(projected_intern_model hashes st(LParamView n)Cap);reflexivity.
Qed.

Lemma succ_model_graph st u dd :
 wordInternModel word LevelKind(constructorSchema CSucc)(encode u)dd(lScratchOn st)
  (succRows(lTablesWords(lPers st)))(succRows(lTablesWords(lScr st)))=
 let '(h,g):=projectedInternModel st(LSuccView u)dd in
 (h,succRows(persistentLevels g),succRows(scratchLevels g)).
Proof.
 unfold wordInternModel,projectedInternModel.
 cbn[lNodeWords levelViewConstructor lStoreGraph persistentLevels scratchLevels levelRowsFind levelRowsSize].
 destruct(find eqb(succRows(lTablesWords(lPers st)))(encode u));[reflexivity|].
 destruct(lScratchOn st);[destruct(find eqb(succRows(lTablesWords(lScr st)))(encode u))|];reflexivity.
Qed.
Theorem succ_intern_model_projection hashes st u : LInternCapacity st(LSuccView u) ->
 wordInternModel word LevelKind(constructorSchema CSucc)(encode u)(hpWord(lStoreDerOfView hashes st(LSuccView u)))
  (lScratchOn st)(succRows(lTablesWords(lPers st)))(succRows(lTablesWords(lScr st)))=
 (snd(lStoreIntern hashes st(LSuccView u)),
  succRows(persistentLevels(lStoreGraph(fst(lStoreIntern hashes st(LSuccView u))))),
  succRows(scratchLevels(lStoreGraph(fst(lStoreIntern hashes st(LSuccView u)))))).
Proof.
 intro Cap;rewrite succ_model_graph,(projected_intern_model hashes st(LSuccView u)Cap);reflexivity.
Qed.

Lemma max_model_graph st u v dd :
 pairLevelInternModel LevelKind(constructorSchema CMax)((encode u,encode v))dd(lScratchOn st)
  (maxRows(lTablesWords(lPers st)))(maxRows(lTablesWords(lScr st)))=
 let '(h,g):=projectedInternModel st(LMaxView u v)dd in
 (h,maxRows(persistentLevels g),maxRows(scratchLevels g)).
Proof.
 unfold pairLevelInternModel,projectedInternModel.
 cbn[lNodeWords levelViewConstructor lStoreGraph persistentLevels scratchLevels levelRowsFind levelRowsSize].
 destruct(find pairEq(maxRows(lTablesWords(lPers st)))((encode u,encode v)));[reflexivity|].
 destruct(lScratchOn st);[destruct(find pairEq(maxRows(lTablesWords(lScr st)))((encode u,encode v)))|];reflexivity.
Qed.
Theorem max_intern_model_projection hashes st u v : LInternCapacity st(LMaxView u v) ->
 pairLevelInternModel LevelKind(constructorSchema CMax)((encode u,encode v))(hpWord(lStoreDerOfView hashes st(LMaxView u v)))
  (lScratchOn st)(maxRows(lTablesWords(lPers st)))(maxRows(lTablesWords(lScr st)))=
 (snd(lStoreIntern hashes st(LMaxView u v)),
  maxRows(persistentLevels(lStoreGraph(fst(lStoreIntern hashes st(LMaxView u v))))),
  maxRows(scratchLevels(lStoreGraph(fst(lStoreIntern hashes st(LMaxView u v)))))).
Proof.
 intro Cap;rewrite max_model_graph,(projected_intern_model hashes st(LMaxView u v)Cap);reflexivity.
Qed.

Lemma imax_model_graph st u v dd :
 pairLevelInternModel LevelKind(constructorSchema CIMax)((encode u,encode v))dd(lScratchOn st)
  (imaxRows(lTablesWords(lPers st)))(imaxRows(lTablesWords(lScr st)))=
 let '(h,g):=projectedInternModel st(LIMaxView u v)dd in
 (h,imaxRows(persistentLevels g),imaxRows(scratchLevels g)).
Proof.
 unfold pairLevelInternModel,projectedInternModel.
 cbn[lNodeWords levelViewConstructor lStoreGraph persistentLevels scratchLevels levelRowsFind levelRowsSize].
 destruct(find pairEq(imaxRows(lTablesWords(lPers st)))((encode u,encode v)));[reflexivity|].
 destruct(lScratchOn st);[destruct(find pairEq(imaxRows(lTablesWords(lScr st)))((encode u,encode v)))|];reflexivity.
Qed.
Theorem imax_intern_model_projection hashes st u v : LInternCapacity st(LIMaxView u v) ->
 pairLevelInternModel LevelKind(constructorSchema CIMax)((encode u,encode v))(hpWord(lStoreDerOfView hashes st(LIMaxView u v)))
  (lScratchOn st)(imaxRows(lTablesWords(lPers st)))(imaxRows(lTablesWords(lScr st)))=
 (snd(lStoreIntern hashes st(LIMaxView u v)),
  imaxRows(persistentLevels(lStoreGraph(fst(lStoreIntern hashes st(LIMaxView u v))))),
  imaxRows(scratchLevels(lStoreGraph(fst(lStoreIntern hashes st(LIMaxView u v)))))).
Proof.
 intro Cap;rewrite imax_model_graph,(projected_intern_model hashes st(LIMaxView u v)Cap);reflexivity.
Qed.

End AguaLTypedLevelInternModel.
Print Assumptions AguaLTypedLevelInternModel.projected_intern_model.
Print Assumptions AguaLTypedLevelInternModel.param_intern_model_projection.
Print Assumptions AguaLTypedLevelInternModel.succ_intern_model_projection.
Print Assumptions AguaLTypedLevelInternModel.max_intern_model_projection.
Print Assumptions AguaLTypedLevelInternModel.imax_intern_model_projection.
