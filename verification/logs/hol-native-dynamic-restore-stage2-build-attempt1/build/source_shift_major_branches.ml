(* Structural transport of the source K, eta, and And major rescues. Every
   fabricated argument is framed from the actual major and normalized type. *)
open Con_leche;;
open Source_major_branches;;
open Source_shift_fabrication;;
open Source_shift_structure;;
let SOURCE_DEPTH_CONST_APPLICATION = prove
 (`!p c us xs. mkAppN(EConst c us)(MAP(source_depthShift p)xs)=source_depthShift p(mkAppN(EConst c us)xs)`,
  REWRITE_TAC[SOURCE_DEPTH_SHIFT_APPS;SOURCE_DEPTH_SHIFT]);;
let SOURCE_CONST_APPLICATION_FRAME = prove
 (`!d c us xs. ALL(source_frame d)xs ==> source_frame d(mkAppN(EConst c us)xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_MKAPPN] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND]);;
let SOURCE_DEPTH_ETA_FAB_ARGS = prove
 (`!tn xs major nf p. source_etaFabArgs tn(MAP(source_depthShift p)xs)(source_depthShift p major)nf=
   MAP(source_depthShift p)(source_etaFabArgs tn xs major nf)`,
  REWRITE_TAC[SOURCE_ETA_FAB_ARGS;MAP_APPEND;GSYM MAP_o;o_DEF;SOURCE_DEPTH_SHIFT]);;
let SOURCE_ETA_FAB_ARGS_FRAME = prove
 (`!d tn xs major nf. ALL(source_frame d)xs /\ source_frame d major ==>
   ALL(source_frame d)(source_etaFabArgs tn xs major nf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ETA_FAB_ARGS;ALL_APPEND;ALL_MAP;o_DEF;SOURCE_FRAME_PROJ;ALL_T]);;
let SOURCE_AND_FAB_ARGS_FRAME = prove
 (`!d tn xs major. ALL(source_frame d)xs /\ source_frame d major ==>
   ALL(source_frame d)(APPEND xs[EProj tn 0 major;EProj tn 1 major])`,
  REWRITE_TAC[ALL_APPEND;ALL;SOURCE_FRAME_PROJ] THEN MESON_TAC[]);;
let SOURCE_DEPTH_AND_FAB_ARGS = prove
 (`!tn xs major p. APPEND(MAP(source_depthShift p)xs)[EProj tn 0(source_depthShift p major);EProj tn 1(source_depthShift p major)]=
   MAP(source_depthShift p)(APPEND xs[EProj tn 0 major;EProj tn 1 major])`,
  REWRITE_TAC[MAP_APPEND;MAP;SOURCE_DEPTH_SHIFT]);;
let SOURCE_DEPTH_MAJOR_AFTER = prove
 (`!env r mode branch rl cvj cnP tn cvT caps p d major tm.
   source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d major /\ source_frame d tm ==>
   source_majorAfter mode r env(SUC d)branch rl cvj cnP tn cvT caps(source_depthShift p major)(source_depthShift p tm)=
   source_depthMap(source_depthShift p)(source_majorAfter mode r env d branch rl cvj cnP tn cvT caps major tm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs tm)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `branch:source_major_branch`(cases "source_major_branch")) THEN
  REWRITE_TAC[SOURCE_MAJOR_AFTER;SOURCE_DEPTH_SHIFT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn tm`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_DEPTH_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN NO_TAC) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP;LET_DEF;LET_END_DEF] THENL
   [REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP]) THEN
    REWRITE_TAC[GSYM RULE_MAP_TAKE;SOURCE_DEPTH_CONST_APPLICATION] THEN
    MATCH_MP_TAC SOURCE_DEPTH_CHECKED_FABRICATION THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_CONST_APPLICATION_FRAME THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN
    REWRITE_TAC[SOURCE_DEPTH_ETA_FAB_ARGS;SOURCE_DEPTH_CONST_APPLICATION] THEN
    SUBGOAL_THEN `source_frame d(mkAppN(EConst(caps_etaCtor caps)a1)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps)))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_CONST_APPLICATION_FRAME THEN ASM_MESON_TAC[SOURCE_ETA_FAB_ARGS_FRAME];ALL_TAC] THEN
    SUBGOAL_THEN `source_scopeAllowed(SUC d)(source_depthShift p(mkAppN(EConst(caps_etaCtor caps)a1)
      (source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps))))(source_depthShift p major)=
      source_scopeAllowed d(mkAppN(EConst(caps_etaCtor caps)a1)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps)))major`
     SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_DEPTH_SCOPE_ALLOWED;SOURCE_FRAME];ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN
    REWRITE_TAC[SOURCE_DEPTH_AND_FAB_ARGS;SOURCE_DEPTH_CONST_APPLICATION] THEN
    MATCH_MP_TAC SOURCE_DEPTH_CHECKED_FABRICATION THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_CONST_APPLICATION_FRAME THEN ASM_MESON_TAC[SOURCE_AND_FAB_ARGS_FRAME]]);;
let SOURCE_MAJOR_AFTER_FRAME = prove
 (`!mode r env d branch rl cvj cnP tn cvT caps major tm v. source_frame d major /\
   source_majorAfter mode r env d branch rl cvj cnP tn cvT caps major tm=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `branch:source_major_branch`(cases "source_major_branch")) THEN
  REWRITE_TAC[SOURCE_MAJOR_AFTER] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn tm`(cases "kexpr")) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_CHECKED_FABRICATION_FRAME;SOURCE_SCOPE_ALLOWED_FRAME;injectivity "sum"]);;
let source_shift_major_branches_theorems=[
 "SOURCE_DEPTH_CONST_APPLICATION",SOURCE_DEPTH_CONST_APPLICATION;
 "SOURCE_CONST_APPLICATION_FRAME",SOURCE_CONST_APPLICATION_FRAME;
 "SOURCE_DEPTH_ETA_FAB_ARGS",SOURCE_DEPTH_ETA_FAB_ARGS;
 "SOURCE_ETA_FAB_ARGS_FRAME",SOURCE_ETA_FAB_ARGS_FRAME;
 "SOURCE_AND_FAB_ARGS_FRAME",SOURCE_AND_FAB_ARGS_FRAME;
 "SOURCE_DEPTH_AND_FAB_ARGS",SOURCE_DEPTH_AND_FAB_ARGS;
 "SOURCE_DEPTH_MAJOR_AFTER",SOURCE_DEPTH_MAJOR_AFTER;
 "SOURCE_MAJOR_AFTER_FRAME",SOURCE_MAJOR_AFTER_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT MAJOR BRANCHES VERIFIED] %s\n%!" name)source_shift_major_branches_theorems;;
