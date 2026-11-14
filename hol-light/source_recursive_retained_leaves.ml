(* Actual positivity executes in the former-stage environment, while the
   retained operator reads normalized syntax in its frozen prior model.
   These leaves require only the actual checker frame preservation, not
   checker soundness for the unrelated frozen interpretation. *)
open Con_leche;;
open Source_recursive_leaf_access;;
let SOURCE_RETAINED_ORDINARY_ACCESS = prove
 (`!S cval env phi rel w checkEnv r fuel ctx prog d kb e st ty st'.
   SetTheory S /\ source_whnfFrames r checkEnv /\ source_frame d e /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))) /\
   source_nestPos r checkEnv ctx fuel prog d kb e st=INR(SourceOrdinary,(ty,st')) ==>
   source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog d)rel(\rho. st_empty S)(source_readAt d ty) /\
   source_fieldSize S w rel(\rho. st_empty S) /\
   source_fieldPt S cval env phi rel(source_readAt d ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_noHoles(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))(source_readAt d ty)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_ORDINARY_READ];ALL_TAC] THEN
  SUBGOAL_THEN `source_constOn S cval env phi rel(source_readAt d ty)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONST_ON_NO_HOLES];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_ACC_CONST;SOURCE_FIELD_SIZE_EMPTY;SOURCE_FIELD_PT_CONST]);;
let SOURCE_RETAINED_HOLE_ACCESS = prove
 (`!S cval env phi rel w checkEnv r fuel ctx prog d kb e st q nf i ty.
   SetTheory S /\ source_whnfFrames r checkEnv /\ source_frame d e /\
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))) /\
   source_call_whnf r checkEnv d e=INR nf /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))nf /\
   getAppFn nf=EFVar i ty /\
   source_nestPos r checkEnv ctx(SUC fuel)prog d kb e st=INR q ==>
   source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog d)rel(\rho. c_unit(st_core S))
     (source_readAt d(FST(SND q))) /\
   source_fieldSize S w rel(\rho. c_unit(st_core S)) /\
   (source_occPtFree S(source_closedOccurrence ctx prog d)rel ==>
     source_fieldPt S cval env phi rel(source_readAt d(FST(SND q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`checkEnv:kenv`;`ctx:source_nest_ctx`;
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
let source_recursive_retained_leaves_theorems = [
 "SOURCE_RETAINED_ORDINARY_ACCESS",SOURCE_RETAINED_ORDINARY_ACCESS;
 "SOURCE_RETAINED_HOLE_ACCESS",SOURCE_RETAINED_HOLE_ACCESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE RETAINED LEAVES VERIFIED] %s\n%!" name)source_recursive_retained_leaves_theorems;;
