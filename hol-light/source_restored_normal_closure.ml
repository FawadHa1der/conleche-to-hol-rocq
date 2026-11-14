(* Restoring temporary former names in the actual normalized constructor
   record preserves loose-index closure; no alternate field carrier is used. *)
open Con_leche;;
open Source_generated_closure;;
open Source_field_frames;;
let SOURCE_REPLACE_CLOSED_IMAGES_BOUND = prove
 (`!e f. (!i x. f i=SOME x ==> source_bvarBound x=0) ==>
   source_bvarBound(source_replaceFVars f e)=source_bvarBound e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND] THEN REPEAT STRIP_TAC THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_BVARBOUND]) THEN ASM_MESON_TAC[]);;
let SOURCE_ROOT_HOLE_IMG_BVAR_CLOSED = prove
 (`!ctx. ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) ==>
   !i x. source_nestHoleImg ctx [] i=SOME x ==> source_bvarBound x=0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN ASM_REWRITE_TAC[SOURCE_BVARBOUND]);;
let SOURCE_RAW_FIELD_FRAMES_BVAR_CLOSED = prove
 (`!fs d. source_rawFieldFrames d fs ==> ALL(\e. source_bvarBound e=0)fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;ALL] THEN
  ASM_MESON_TAC[SOURCE_FRAME]);;
let SOURCE_NEST_CTOR_NF_BVAR_CLOSED = prove
 (`!ctx prog hi us ds cv fs body.
   (!i x. source_nestHoleImg ctx prog i=SOME x ==> source_bvarBound x=0) /\
   source_rawFieldFrames hi fs /\ source_frame(hi+LENGTH fs)body ==>
   source_bvarBound(source_nfType(source_nestCtorNf ctx prog hi us ds cv fs body))=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NEST_CTOR_NF;SOURCE_NFTYPE] THEN
  MP_TAC(SPECL[`source_closeTelescope fs hi body`;`source_nestHoleImg ctx prog`]SOURCE_REPLACE_CLOSED_IMAGES_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_TELESCOPE_BVAR_CLOSED THEN
  ASM_MESON_TAC[SOURCE_RAW_FIELD_FRAMES_BVAR_CLOSED;SOURCE_FRAME]);;
let SOURCE_ROOT_NEST_FIELDS_NF_CLOSED = prove
 (`!ctx r env fuel n crest st ks fs body st' us cv.
   source_whnfFrames r env /\ source_frame(source_hiAt ctx 0)crest /\
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_nestFields(source_nestPos r env ctx fuel)[](source_hiAt ctx 0)n 0 crest st=INR(ks,(fs,(body,st'))) ==>
   source_bvarBound(source_nfType(source_nestCtorNf ctx [](source_hiAt ctx 0)us(source_ctxParams ctx)cv fs body))=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=n` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`[]:source_nest_hole list`;
    `source_hiAt ctx 0`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`fs:kexpr list`;
    `body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NEST_CTOR_NF_BVAR_CLOSED THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ROOT_HOLE_IMG_BVAR_CLOSED]);;
let source_restored_normal_closure_theorems=[
 "SOURCE_REPLACE_CLOSED_IMAGES_BOUND",SOURCE_REPLACE_CLOSED_IMAGES_BOUND;
 "SOURCE_ROOT_HOLE_IMG_BVAR_CLOSED",SOURCE_ROOT_HOLE_IMG_BVAR_CLOSED;
 "SOURCE_RAW_FIELD_FRAMES_BVAR_CLOSED",SOURCE_RAW_FIELD_FRAMES_BVAR_CLOSED;
 "SOURCE_NEST_CTOR_NF_BVAR_CLOSED",SOURCE_NEST_CTOR_NF_BVAR_CLOSED;
 "SOURCE_ROOT_NEST_FIELDS_NF_CLOSED",SOURCE_ROOT_NEST_FIELDS_NF_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESTORED NORMAL CLOSURE VERIFIED] %s\n%!" name)source_restored_normal_closure_theorems;;
