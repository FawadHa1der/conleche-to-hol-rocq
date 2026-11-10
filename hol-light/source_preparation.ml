(* Complete source prepareD, including ground hoist and both receipts. *)
open Con_leche;;
open Source_prepare_front;;
open Source_front_shape;;
open Source_front_size;;
open Source_hoist_targets;;
open Source_hoist_sort;;
let SOURCE_HOIST = new_definition
 `source_hoist ds=let target=source_hTargets ds in if source_hEmpty target then(ds,[])else source_hApply ds target`;;
let source_prepared_INDUCT,source_prepared_RECURSION = define_type
 "source_prepared = SourcePrepared (kdeclaration list) num (kname list)";;
let SOURCE_PREPARED_DECLS = new_recursive_definition source_prepared_RECURSION
 `source_preparedDecls(SourcePrepared ds n moved)=ds`;;
let SOURCE_PREPARED_SYNTH = new_recursive_definition source_prepared_RECURSION
 `source_preparedSynth(SourcePrepared ds n moved)=n`;;
let SOURCE_PREPARED_HOISTED = new_recursive_definition source_prepared_RECURSION
 `source_preparedHoisted(SourcePrepared ds n moved)=moved`;;
let SOURCE_PREPARE_D = new_definition
 `source_prepareD pre ds=let fr=source_front pre ds in let hm=source_hoist(APPEND(FST fr)(SND fr)) in
  SourcePrepared(FST hm)(LENGTH(FST hm)-LENGTH ds)(SND hm)`;;
let SOURCE_PREPARE = new_definition `source_prepare pre ds=source_preparedDecls(source_prepareD pre ds)`;;
let SOURCE_HOIST_COUNT = prove
 (`!ds d. source_declCount d(FST(source_hoist ds))=source_declCount d ds`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HOIST;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST;SOURCE_H_APPLY_COUNT]);;
let SOURCE_HOIST_LENGTH = prove
 (`!ds. LENGTH(FST(source_hoist ds))=LENGTH ds`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_HOIST;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST;SOURCE_H_APPLY_LENGTH]);;
let SOURCE_HOIST_IDENTITY = prove
 (`!ds. source_hEmpty(source_hTargets ds) ==> source_hoist ds=(ds,[])`,
  SIMP_TAC[SOURCE_HOIST;LET_DEF;LET_END_DEF]);;
let SOURCE_PREPARE_COUNTS = prove
 (`!pre ds d. source_declCount d(source_prepare pre ds)=source_declCount d ds+source_declCount d(source_frontExtra pre ds)`,
  REWRITE_TAC[SOURCE_PREPARE;SOURCE_PREPARE_D;LET_DEF;LET_END_DEF;SOURCE_PREPARED_DECLS;SOURCE_HOIST_COUNT;SOURCE_FRONT_COUNTS]);;
let SOURCE_PREPARE_SYNTHESISED = prove
 (`!pre ds. source_preparedSynth(source_prepareD pre ds)=LENGTH(source_frontExtra pre ds)`,
  REWRITE_TAC[SOURCE_PREPARE_D;LET_DEF;LET_END_DEF;SOURCE_PREPARED_SYNTH;SOURCE_HOIST_LENGTH;SOURCE_FRONT_SIZE;ADD_SUB2]);;
let SOURCE_PREPARE_HOISTED = prove
 (`!pre ds. source_preparedHoisted(source_prepareD pre ds)=SND(source_hoist(APPEND(FST(source_front pre ds))(SND(source_front pre ds))))`,
  REWRITE_TAC[SOURCE_PREPARE_D;LET_DEF;LET_END_DEF;SOURCE_PREPARED_HOISTED]);;
let SOURCE_PREPARE_KEEPS = prove
 (`!pre ds d. MEM d ds ==> MEM d(source_prepare pre ds)`,
  REWRITE_TAC[SOURCE_DECL_COUNT_MEM;SOURCE_PREPARE_COUNTS;ADD_EQ_0] THEN MESON_TAC[]);;
let SOURCE_PREPARE_PROPERTY = prove
 (`!pre ds P. ALL P pre /\ ALL P ds ==> ALL P(source_prepare pre ds)`,
  REWRITE_TAC[GSYM ALL_MEM;SOURCE_DECL_COUNT_MEM;SOURCE_PREPARE_COUNTS;ADD_EQ_0] THEN
  MESON_TAC[SOURCE_FRONT_EXTRA_MEM;GSYM SOURCE_DECL_COUNT_MEM]);;
let source_preparation_theorems = [
 "SOURCE_HOIST_COUNT",SOURCE_HOIST_COUNT;
 "SOURCE_HOIST_LENGTH",SOURCE_HOIST_LENGTH;
 "SOURCE_HOIST_IDENTITY",SOURCE_HOIST_IDENTITY;
 "SOURCE_PREPARE_COUNTS",SOURCE_PREPARE_COUNTS;
 "SOURCE_PREPARE_SYNTHESISED",SOURCE_PREPARE_SYNTHESISED;
 "SOURCE_PREPARE_HOISTED",SOURCE_PREPARE_HOISTED;
 "SOURCE_PREPARE_KEEPS",SOURCE_PREPARE_KEEPS;
 "SOURCE_PREPARE_PROPERTY",SOURCE_PREPARE_PROPERTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREPARATION VERIFIED] %s\n%!" name)source_preparation_theorems;;
