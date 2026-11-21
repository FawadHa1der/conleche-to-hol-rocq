(* Indexed variable lists split at the exact enclosing stack boundary. *)
open Con_leche;;
open Source_group_image_frame;;
open Source_container_hole_frames;;
open Source_bulk_syntax;;
let SOURCE_POS_MAP_IDX_EL = prove
 (`!f:num->A->B. !xs i. i<LENGTH xs ==> EL i(source_mapIdx f xs)=f i(EL i xs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`f:num->A->B`;`xs:A list`;`i:num`;`EL i(xs:A list)`] SOURCE_MAP_IDX_NTH) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[]);;
let SOURCE_POS_MAP_IDX_MAP = prove
 (`!f:num->B->C. !g:A->B. !xs.
   source_mapIdx f(MAP g xs)=source_mapIdx(\i x. f i(g x))xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIST_EQ;SOURCE_MAP_IDX_LENGTH;LENGTH_MAP] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_POS_MAP_IDX_EL;LENGTH_MAP;EL_MAP]);;
let SOURCE_POS_MAP_IDX_APPEND = prove
 (`!f:num->A->B. !xs ys.
   source_mapIdx f(APPEND xs ys)=APPEND(source_mapIdx f xs)
    (source_mapIdx(\i x. f(LENGTH xs+i)x)ys)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIST_EQ;SOURCE_MAP_IDX_LENGTH;LENGTH_APPEND] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i<LENGTH(xs:A list)` THENL
   [ASM_SIMP_TAC[SOURCE_POS_MAP_IDX_EL;SOURCE_MAP_IDX_LENGTH;LENGTH_APPEND;EL_APPEND];
    SUBGOAL_THEN `i-LENGTH(xs:A list)<LENGTH(ys:A list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_BULK_SUB_LT;NOT_LT];ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(xs:A list)+(i-LENGTH xs)=i` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUB_ADD;ADD_SYM;NOT_LT];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_POS_MAP_IDX_EL;SOURCE_MAP_IDX_LENGTH;LENGTH_APPEND;EL_APPEND]]);;
let source_positivity_stack_indices_theorems=[
 "SOURCE_POS_MAP_IDX_EL",SOURCE_POS_MAP_IDX_EL;
 "SOURCE_POS_MAP_IDX_MAP",SOURCE_POS_MAP_IDX_MAP;
 "SOURCE_POS_MAP_IDX_APPEND",SOURCE_POS_MAP_IDX_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY STACK INDICES VERIFIED] %s\n%!" name)source_positivity_stack_indices_theorems;;
