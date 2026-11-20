(* The generated opening uses another base index. Its erased variables
   are the exact renamed variables of the original checker opening. *)
open Con_leche;;
open Source_free_renaming;;
open Source_generated_arguments;;
let SOURCE_MOVE_INDEX = new_definition
 `source_moveIndex a b i=if i<a then i else b+(i-a)`;;
let SOURCE_MOVE_INDEX_BELOW = prove
 (`!a b i. i<a ==> source_moveIndex a b i=i`,
  SIMP_TAC[SOURCE_MOVE_INDEX]);;
let SOURCE_MOVE_INDEX_OPEN = prove
 (`!a b i. source_moveIndex a b(a+i)=b+i`,
  REWRITE_TAC[SOURCE_MOVE_INDEX;GSYM NOT_LE;LE_ADD;ADD_SUB2]);;
let SOURCE_MOVE_OPEN_PHS = prove
 (`!n a b. MAP(source_renameFree(source_moveIndex a b))(source_openPhs n a)=source_openPhs n b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP;SOURCE_OPEN_PHS_LENGTH] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;SOURCE_OPEN_PHS_LENGTH;SOURCE_OPEN_PHS_EL;SOURCE_RENAME_FREE_CLAUSES;SOURCE_MOVE_INDEX_OPEN]);;
let SOURCE_OPENING_RENAMED_VARIABLES = prove
 (`!n e a xs tail f b ys result.
   source_openPisAtFvars n e a=SOME(xs,tail) /\ source_openPisAtFvars n f b=SOME(ys,result) ==>
   MAP(source_renameFree(source_moveIndex a b))xs=MAP source_eraseFVarTys ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP source_eraseFVarTys xs=source_openPhs n a /\
    MAP source_eraseFVarTys ys=source_openPhs n b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_ERASED_VARIABLES];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`a:num`;`b:num`]SOURCE_MOVE_OPEN_PHS) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)[GSYM(ASSUME `MAP source_eraseFVarTys xs=source_openPhs n a`)] THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_RENAME_FREE_ERASE;ETA_AX] THEN ASM_REWRITE_TAC[]);;
let SOURCE_MOVE_BELOW_ERASE = prove
 (`!e a b. source_fvarRange e<=a ==>
   source_renameFree(source_moveIndex a b)e=source_eraseFVarTys e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RENAME_FREE_BELOW THEN
  EXISTS_TAC `a:num` THEN ASM_SIMP_TAC[SOURCE_MOVE_INDEX_BELOW]);;
let source_opening_renaming_theorems=[
 "SOURCE_MOVE_INDEX_BELOW",SOURCE_MOVE_INDEX_BELOW;
 "SOURCE_MOVE_INDEX_OPEN",SOURCE_MOVE_INDEX_OPEN;
 "SOURCE_MOVE_OPEN_PHS",SOURCE_MOVE_OPEN_PHS;
 "SOURCE_OPENING_RENAMED_VARIABLES",SOURCE_OPENING_RENAMED_VARIABLES;
 "SOURCE_MOVE_BELOW_ERASE",SOURCE_MOVE_BELOW_ERASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE OPENING RENAMING VERIFIED] %s\n%!" name)source_opening_renaming_theorems;;
