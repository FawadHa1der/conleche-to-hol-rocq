(* The active nested-container stack restores only closed names. This uses
   the exact source stack and the existing normalized constructor record. *)
open Con_leche;;
open Source_generated_closure;;
open Source_restored_normal_closure;;
let SOURCE_NEST_STACK_CLOSED = new_definition
 `source_nestStackClosed prog <=> ALL(\h. ALL(\e. source_bvarBound e=0)(source_keyArgs(source_holeKey h)))prog`;;
let SOURCE_NEST_HOLE_IMG_BVAR_CLOSED = prove
 (`!prog ctx. source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) ==>
   !i x. source_nestHoleImg ctx prog i=SOME x ==> source_bvarBound x=0`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_STACK_CLOSED;ALL] THEN MESON_TAC[SOURCE_ROOT_HOLE_IMG_BVAR_CLOSED];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_STACK_CLOSED;ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i x. source_nestHoleImg ctx t i=SOME x ==> source_bvarBound x=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_STACK_CLOSED];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN REWRITE_TAC[SOURCE_BVARBOUND;ALL_MAP] THEN
    UNDISCH_TAC `ALL(\e. source_bvarBound e=0)(source_keyArgs(source_holeKey h))` THEN
    MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL[`x:kexpr`;`source_nestHoleImg ctx t`]SOURCE_REPLACE_CLOSED_IMAGES_BOUND) THEN ASM_REWRITE_TAC[o_DEF] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_NEST_FRAME_STACK_CLOSED = prove
 (`!prog ds (grp:(kname#kexpr)list) us hi. source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)ds ==>
   source_nestStackClosed(APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog)`,
  REWRITE_TAC[SOURCE_NEST_STACK_CLOSED;ALL_APPEND;SOURCE_ALL_REVERSE;ALL_MAP;SOURCE_HOLEKEY;SOURCE_KEYARGS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[o_DEF;SOURCE_HOLEKEY;SOURCE_KEYARGS;ALL_T]);;
let SOURCE_NEST_WALK_STACK_CLOSED = prove
 (`!ctx prog ds. source_nestStackClosed prog ==> source_nestStackClosed(source_nestWalkStack ctx prog ds)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NEST_STACK_CLOSED;ALL]);;
let SOURCE_NEST_FIELDS_NF_CLOSED = prove
 (`!ctx r env fuel prog hi n crest st ks fs body st' us ds cv.
   source_whnfFrames r env /\ source_frame hi crest /\ source_nestStackClosed prog /\
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi n 0 crest st=INR(ks,(fs,(body,st'))) ==>
   source_bvarBound(source_nfType(source_nestCtorNf ctx prog hi us ds cv fs body))=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=n` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
    `hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`fs:kexpr list`;
    `body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NEST_CTOR_NF_BVAR_CLOSED THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NEST_HOLE_IMG_BVAR_CLOSED]);;
let source_nested_image_closure_theorems=[
 "SOURCE_NEST_HOLE_IMG_BVAR_CLOSED",SOURCE_NEST_HOLE_IMG_BVAR_CLOSED;
 "SOURCE_NEST_FRAME_STACK_CLOSED",SOURCE_NEST_FRAME_STACK_CLOSED;
 "SOURCE_NEST_WALK_STACK_CLOSED",SOURCE_NEST_WALK_STACK_CLOSED;
 "SOURCE_NEST_FIELDS_NF_CLOSED",SOURCE_NEST_FIELDS_NF_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NESTED IMAGE CLOSURE VERIFIED] %s\n%!" name)source_nested_image_closure_theorems;;
