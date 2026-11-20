(* Reindex the actual frame holes by the stored group's member names.
   Repeated names use exactly the source's first-match lookup. *)
open Con_leche;;
open Source_replacement_congruence;;
open Source_projected_member_metadata;;
open Source_nonrecursive_syntax;;
let SOURCE_FIND_INDEX_PRESENT = prove
 (`!names:kname list. !c. MEM c names <=> ?i. source_findIndex c names=SOME i`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM;SOURCE_FIND_INDEX;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM;SOURCE_FIND_INDEX] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THENL [MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_findIndex(c:kname)(t:kname list)`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_REORDERED_HOLES = new_definition
 `source_reorderedHoles(names:kname list)(gnames:kname list)(holes:kexpr list)=
   MAP(\c. source_getDefault holes(match source_findIndex c gnames with SOME i -> i | NONE -> 0)(EBVar 0))names`;;
let SOURCE_REORDERED_HOLE_AT = prove
 (`!names gnames holes c i j.
   source_findIndex c gnames=SOME i /\ source_findIndex c names=SOME j /\
   LENGTH gnames<=LENGTH holes ==>
   source_nthOption holes i=SOME(EL i holes) /\
   source_nthOption(source_reorderedHoles names gnames holes)j=SOME(EL i holes)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<LENGTH(holes:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_BOUND;LTE_TRANS];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[SOURCE_NTH_OPTION];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_REORDERED_HOLES;SOURCE_NTH_OPTION_MAP] THEN
  SUBGOAL_THEN `source_nthOption(names:kname list)j=SOME c` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_NTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_GET_DEFAULT]);;
let SOURCE_KEY_MAP_HOLE = prove
 (`!ds holes i. source_nestKeyMap ds holes(LENGTH ds+i)=source_nthOption holes i`,
  REWRITE_TAC[SOURCE_NEST_KEY_MAP;GSYM NOT_LE;LE_ADD;ADD_SUB2]);;
let SOURCE_REORDERED_HOLES_ALL = prove
 (`!names gnames holes P.
   (!c. MEM c gnames <=> MEM c names) /\ LENGTH gnames<=LENGTH holes /\ ALL P holes ==>
   ALL P(source_reorderedHoles names gnames holes)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_REORDERED_HOLES;GSYM ALL_MEM;MEM_MAP] THEN X_GEN_TAC `h:kexpr` THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kname` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?i. source_findIndex(c:kname)(gnames:kname list)=SOME i`
    (X_CHOOSE_THEN `i:num` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_PRESENT];ALL_TAC] THEN
  SUBGOAL_THEN `i<LENGTH(holes:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_BOUND;LTE_TRANS];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_MEM;MEM_EL]);;
let SOURCE_GROUP_CANON_IMAGES = prove
 (`!names gnames ds holes us c vs.
   (!c. MEM c gnames <=> MEM c names) /\ LENGTH gnames<=LENGTH holes ==>
   source_optionMap(source_replaceFVars(source_nestKeyMap ds holes))
    (source_nestCanonSub gnames us(LENGTH ds)c vs)=
   source_optionMap(source_replaceFVars(source_nestKeyMap ds(source_reorderedHoles names gnames holes)))
    (source_nestCanonSub names us(LENGTH ds)c vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_OPTION_MAP] THEN
  ASM_CASES_TAC `MEM(c:kname)gnames` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~MEM(c:kname)names` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_FIND_INDEX_ABSENT;SOURCE_OPTION_MAP]] THEN
  SUBGOAL_THEN `?i j. source_findIndex(c:kname)(gnames:kname list)=SOME i /\ source_findIndex c names=SOME j`
    (X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_PRESENT];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`gnames:kname list`;`holes:kexpr list`;`c:kname`;`i:num`;`j:num`]
    SOURCE_REORDERED_HOLE_AT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_REPLACE_FVARS;SOURCE_KEY_MAP_HOLE]);;
let SOURCE_GROUP_REPLACEMENT = prove
 (`!e names gnames ds holes us.
   (!c. MEM c gnames <=> MEM c names) /\ LENGTH gnames<=LENGTH holes /\
   source_fvarRange e<=LENGTH ds ==>
   source_replaceFVars(source_nestKeyMap ds holes)
    (source_replaceApps(source_nestCanonSub gnames us(LENGTH ds))0(LENGTH ds)e)=
   source_replaceFVars(source_nestKeyMap ds(source_reorderedHoles names gnames holes))
    (source_replaceApps(source_nestCanonSub names us(LENGTH ds))0(LENGTH ds)e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_REPLACE_APPS_REPLACE_FVARS_CONGR THEN
  EXISTS_TAC `LENGTH(ds:kexpr list)` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_GROUP_CANON_IMAGES];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_NEST_KEY_MAP]]);;
let source_group_replacement_theorems=[
 "SOURCE_FIND_INDEX_PRESENT",SOURCE_FIND_INDEX_PRESENT;
 "SOURCE_REORDERED_HOLE_AT",SOURCE_REORDERED_HOLE_AT;
 "SOURCE_KEY_MAP_HOLE",SOURCE_KEY_MAP_HOLE;
 "SOURCE_REORDERED_HOLES_ALL",SOURCE_REORDERED_HOLES_ALL;
 "SOURCE_GROUP_CANON_IMAGES",SOURCE_GROUP_CANON_IMAGES;
 "SOURCE_GROUP_REPLACEMENT",SOURCE_GROUP_REPLACEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP REPLACEMENT VERIFIED] %s\n%!" name)source_group_replacement_theorems;;
