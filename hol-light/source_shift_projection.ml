(* Literal preparation and source field selection commute with depth changes.
   Successful selected fields inherit their frame from actual constructor
   arguments, using the source arity and index checks. *)
open Con_leche;;
open Source_projection_select;;
open Source_shift_literal;;
open Source_shift_calls;;
let SOURCE_LITERAL_FRAME = prove
 (`!d l. source_frame d(ELit l)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND]);;
let SOURCE_DEPTH_PROJ_LITERAL = prove
 (`!l env r p d. source_callsShift env r /\ p<=d ==>
   source_projLitToCtor r env(SUC d)(source_depthShift p(ELit l))=
   source_depthMap(source_depthShift p)(source_projLitToCtor r env d(ELit l))`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_PROJ_LIT_TO_CTOR;SOURCE_DEPTH_MAP] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_SHIFT] THEN
  SUBGOAL_THEN `source_frame d(strLitToConstructor a)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_STR_CTOR_CLOSED];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT;SOURCE_DEPTH_STR_CTOR]);;
let SOURCE_DEPTH_PROJ_LIT = prove
 (`!e env r p d. source_callsShift env r /\ p<=d /\ source_frame d e ==>
   source_projLitToCtor r env(SUC d)(source_depthShift p e)=
   source_depthMap(source_depthShift p)(source_projLitToCtor r env d e)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_PROJ_LITERAL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_PROJ_LIT_TO_CTOR;SOURCE_DEPTH_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PROJ_LIT_TO_CTOR;SOURCE_DEPTH_MAP]));;
let SOURCE_PROJ_LITERAL_FRAME = prove
 (`!l env r d v. source_callsFrames env r /\ source_projLitToCtor r env d(ELit l)=INR v ==> source_frame d v`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROJ_LIT_TO_CTOR;injectivity "sum"] THENL
   [MESON_TAC[SOURCE_LITERAL_FRAME];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN
    ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_CLOSED_FRAME;SOURCE_STR_CTOR_CLOSED;SOURCE_LITERAL_FRAME]]);;
let SOURCE_PROJ_LIT_FRAME = prove
 (`!e env r d v. source_callsFrames env r /\ source_frame d e /\ source_projLitToCtor r env d e=INR v ==> source_frame d v`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROJ_LIT_TO_CTOR;injectivity "sum"] THEN
  MESON_TAC[REWRITE_RULE[SOURCE_PROJ_LIT_TO_CTOR]SOURCE_PROJ_LITERAL_FRAME]);;
let SOURCE_DEPTH_REDUCE_PROJECTION = prove
 (`!mode env r p d sn i c. source_callsShift env r /\ p<=d /\ source_frame d c ==>
   source_reduceProjCore mode r env(SUC d)sn i(source_depthShift p c)=
   source_depthMap(source_optionMap(source_depthShift p))(source_reduceProjCore mode r env d sn i c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_SELECT_REFERENCE] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_PROJ_LIT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_PROJECTION_SELECT]]);;
let SOURCE_REDUCE_PROJECTION_FRAME = prove
 (`!mode env r d sn i c v. source_callsFrames env r /\ source_frame d c /\
   source_reduceProjCore mode r env d sn i c=INR(SOME v) ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_SELECT_REFERENCE;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  MESON_TAC[SOURCE_PROJ_LIT_FRAME;SOURCE_PROJECTION_SELECT_FRAME]);;
let source_shift_projection_theorems = [
 "SOURCE_LITERAL_FRAME",SOURCE_LITERAL_FRAME;
 "SOURCE_DEPTH_PROJ_LITERAL",SOURCE_DEPTH_PROJ_LITERAL;
 "SOURCE_DEPTH_PROJ_LIT",SOURCE_DEPTH_PROJ_LIT;
 "SOURCE_PROJ_LITERAL_FRAME",SOURCE_PROJ_LITERAL_FRAME;
 "SOURCE_PROJ_LIT_FRAME",SOURCE_PROJ_LIT_FRAME;
 "SOURCE_DEPTH_REDUCE_PROJECTION",SOURCE_DEPTH_REDUCE_PROJECTION;
 "SOURCE_REDUCE_PROJECTION_FRAME",SOURCE_REDUCE_PROJECTION_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT PROJECTION VERIFIED] %s\n%!" name)source_shift_projection_theorems;;
