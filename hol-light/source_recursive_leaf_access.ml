(* Accessibility for the executed ordinary and free-hole positivity leaves.
   The arguments use the real no-occurrence guards and closing frame; the
   singleton support records every actual argument, including proof values. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_family;;
open Source_ordinary_ctor;;
open Source_recursive_fields;;
open Source_recursive_occurrence_slots;;
open Source_recursive_hole_run;;
let SOURCE_FIELD_SIZE_EMPTY = prove
 (`!S w r. SetTheory S ==> source_fieldSize S w r(\rho. st_empty S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_FIELD_SIZE;SOURCE_SMALL_AT] THEN
  ASM_SIMP_TAC[ST_EMPTY_CORE;st_mem;st_tg;C_EMPTY_MEM_TG;GSYM SET_THEORY]);;
let SOURCE_FIELD_SIZE_UNIT = prove
 (`!S w r. SetTheory S ==> source_fieldSize S w r(\rho. c_unit(st_core S))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_FIELD_SIZE;SOURCE_SMALL_AT] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[c_unit;st_mem] THEN MATCH_MP_TAC C_TG_SING_MEM THEN
  ASM_SIMP_TAC[GSYM SET_THEORY;st_tg;C_TG_POS] THEN
  MP_TAC(SPECL[`S:st_ops`;`w:num`]SOURCE_SMALL_PT) THEN
  ASM_REWRITE_TAC[SOURCE_SMALL_AT;st_mem;st_pt;st_tg]);;
let SOURCE_FRAMED_ARGUMENTS_CONSTANT = prove
 (`!S cval env phi rel d names lo hi e. source_frame d e /\
   ALL(\a. ~source_nestOcc names lo hi a)(getAppArgs e) /\
   source_agreesOff rel(source_closedHoles d lo hi) ==>
   ALL(source_constOn S cval env phi rel)(MAP(source_readAt d)(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`names:kname list`;`lo:num`;`hi:num`;`e:kexpr`] SOURCE_FRAMED_RETURN_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  ASM_MESON_TAC[SOURCE_CONST_ON_NO_HOLES]);;
let SOURCE_CHECKED_ORDINARY_ACCESS = prove
 (`!S cval env phi rel w r fuel ctx prog d kb e st ty st'.
   SetTheory S /\ source_whnfFrames r env /\ source_frame d e /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))) /\
   source_nestPos r env ctx fuel prog d kb e st=INR(SourceOrdinary,(ty,st')) ==>
   source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog d)rel(\rho. st_empty S)(source_readAt d ty) /\
   source_fieldSize S w rel(\rho. st_empty S) /\
   source_fieldPt S cval env phi rel(source_readAt d ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_noHoles(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))(source_readAt d ty)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_ORDINARY_READ];ALL_TAC] THEN
  SUBGOAL_THEN `source_constOn S cval env phi rel(source_readAt d ty)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONST_ON_NO_HOLES];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_ACC_CONST;SOURCE_FIELD_SIZE_EMPTY;SOURCE_FIELD_PT_CONST]);;
let SOURCE_CHECKED_HOLE_ACCESS = prove
 (`!S cval env phi rel w r fuel ctx prog d kb e st q nf i ty.
   SetTheory S /\ source_whnfFrames r env /\ source_frame d e /\
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))) /\
   source_call_whnf r env d e=INR nf /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))nf /\
   getAppFn nf=EFVar i ty /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q ==>
   source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog d)rel(\rho. c_unit(st_core S))
     (source_readAt d(FST(SND q))) /\
   source_fieldSize S w rel(\rho. c_unit(st_core S)) /\
   (source_occPtFree S(source_closedOccurrence ctx prog d)rel ==>
     source_fieldPt S cval env phi rel(source_readAt d(FST(SND q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;`d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;
    `q:source_nest_kind#(kexpr#source_nest_state)`;`nf:kexpr`;`i:num`;`ty:kexpr`]
    SOURCE_NEST_POS_HOLE_COORDINATE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constOn S cval env phi rel)(MAP(source_readAt d)(getAppArgs nf))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_ARGUMENTS_CONSTANT THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d nf=mkAppN(EBVar(d-1-i))(MAP(source_readAt d)(getAppArgs nf))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_ACC_HOLE THEN ASM_REWRITE_TAC[LENGTH_MAP];
    ASM_SIMP_TAC[SOURCE_FIELD_SIZE_UNIT];
    DISCH_TAC THEN MATCH_MP_TAC SOURCE_FIELD_PT_HOLE THEN
    EXISTS_TAC `source_closedOccurrence ctx prog d` THEN ASM_REWRITE_TAC[LENGTH_MAP]]);;
let source_recursive_leaf_access_theorems = [
 "SOURCE_FIELD_SIZE_EMPTY",SOURCE_FIELD_SIZE_EMPTY;
 "SOURCE_FIELD_SIZE_UNIT",SOURCE_FIELD_SIZE_UNIT;
 "SOURCE_FRAMED_ARGUMENTS_CONSTANT",SOURCE_FRAMED_ARGUMENTS_CONSTANT;
 "SOURCE_CHECKED_ORDINARY_ACCESS",SOURCE_CHECKED_ORDINARY_ACCESS;
 "SOURCE_CHECKED_HOLE_ACCESS",SOURCE_CHECKED_HOLE_ACCESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE LEAF ACCESS VERIFIED] %s\n%!" name)source_recursive_leaf_access_theorems;;
