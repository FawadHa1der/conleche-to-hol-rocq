(* Closing a scoped source expression bounds every resulting de Bruijn
   position. Constructor domains therefore ignore the valuation below their
   actual parameter/member/field prefix. *)
open Con_leche;;
open Source_raw_result_values;;
open Source_ordinary_result_bounds;;
open Source_result_parameter_indices;;
open Source_closed_field_weakening;;
open Source_recursive_occurrence_slots;;
let SOURCE_CLOSE_READING_BOUNDS = prove
 (`!e d k. source_fvarRange e<=d /\ source_bvarBound e<=k ==>
   source_fvarRange(source_closeN d k e)=0 /\ source_bvarBound(source_closeN d k e)<=d+k`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;SOURCE_CLOSEN;UC_MAX_LE;SOURCE_PRE_LE;LE_0;LEVEL_MAX_ZERO] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LAST_INDEX_BOUND;LE_SUC_LT;LT_ADD_LCANCEL;ADD_SYM;ADD_CLAUSES;LE_ADD;LE_TRANS]);;
let SOURCE_FRAMED_READING_BOUNDS = prove
 (`!d e. source_frame d e ==> source_fvarRange(source_readAt d e)=0 /\ source_bvarBound(source_readAt d e)<=d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`d:num`;`0`]SOURCE_CLOSE_READING_BOUNDS) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_READ_AT;ADD_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE;LE]);;
let SOURCE_READ_CTOR_PREFIX_BOUNDS = prove
 (`!e d n fs body. source_fvarRange(source_readAt d e)=0 /\ source_bvarBound(source_readAt d e)<=d /\
   source_stripPis n(source_readAt d e)=SOME(fs,body) ==>
   source_rawTelescopeBounds 0 d fs /\
   ALL(\a. source_fvarRange a=0 /\ source_bvarBound a<=d+n)(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`source_readAt d e`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_MK_PIS_FIELD_BOUNDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange body=0 /\ source_bvarBound body<=d+n` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`body:kexpr`;`0`;`d:num`]SOURCE_MK_PIS_RESULT_BOUNDS) THEN
    ASM_REWRITE_TAC[LE_0;LE];ALL_TAC] THEN
  MP_TAC(SPECL[`body:kexpr`;`0`]SOURCE_APP_ARGS_RANGE) THEN
  MP_TAC(SPECL[`body:kexpr`;`d+n`]SOURCE_APP_ARGS_BVAR_BOUND) THEN
  ASM_REWRITE_TAC[LE_0] THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[LE]);;
let source_closed_reading_bounds_theorems=[
 "SOURCE_CLOSE_READING_BOUNDS",SOURCE_CLOSE_READING_BOUNDS;
 "SOURCE_FRAMED_READING_BOUNDS",SOURCE_FRAMED_READING_BOUNDS;
 "SOURCE_READ_CTOR_PREFIX_BOUNDS",SOURCE_READ_CTOR_PREFIX_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLOSED READING BOUNDS VERIFIED] %s\n%!" name)source_closed_reading_bounds_theorems;;
