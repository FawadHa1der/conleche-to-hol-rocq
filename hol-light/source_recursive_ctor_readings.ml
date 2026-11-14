(* Actual successful constructor normalization supplies ordinary-reading
   invariance for the exact recorded fields, without an ordinary-only premise. *)
open Con_leche;;
open Source_ctor_output;;
open Source_constructor_reading_parts;;
open Source_recursive_u4_guard;;
open Source_recursive_ordinary_readings;;
let SOURCE_CHECKED_CTOR_ORDINARY_READINGS = prove
 (`!ctx r checkEnv fuel prog us ds names holes cv nf cs st ks closed outs st' k S cval env phi.
   source_whnfFrames r checkEnv /\ LENGTH names=LENGTH holes /\ LENGTH(APPEND ds holes)=source_ctxNumParams ctx+k /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   source_hiAt ctx(LENGTH prog)=(source_ctxNumParams ctx+k) /\
   source_nestCtors ctx r checkEnv(\crest. source_nestPos r checkEnv ctx(fuel crest))prog (source_ctxNumParams ctx+k) us ds names holes
     (CONS(cv,nf)cs)st=INR(CONS(ks,closed)outs,st') ==>
   source_ordinaryReadings S cval env phi k(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))0
     (source_readCtorFields (source_ctxNumParams ctx+k) nf closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;
    `\crest. source_nestPos r checkEnv ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`source_ctxNumParams ctx+k`;
    `us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;
    `st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]
    SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_frame (source_ctxNumParams ctx+k) crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`]SOURCE_CREST_FRAME) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames (source_ctxNumParams ctx+k) nds /\ source_frame((source_ctxNumParams ctx+k)+nf)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`(fuel:kexpr->num)crest`;
      `prog:source_nest_hole list`;`source_ctxNumParams ctx+k`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields (source_ctxNumParams ctx+k) nf closed=source_readFields (source_ctxNumParams ctx+k) nds` SUBST1_TAC THENL
   [MP_TAC(SPECL[`source_ctxNumParams ctx+k`;`nf:num`;`closed:kexpr`;`source_readFields (source_ctxNumParams ctx+k) nds`;`source_readAt((source_ctxNumParams ctx+k)+nf)body`]SOURCE_READ_CTOR_EXACT) THEN
    ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;SOURCE_READ_CLOSE_TELESCOPE] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;
    `\crest. source_nestPos r checkEnv ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`source_ctxNumParams ctx+k`;
    `us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;
    `st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]
    SOURCE_NEST_CTOR_U4_GUARD) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`(fuel:kexpr->num)crest`;
    `prog:source_nest_hole list`;`source_ctxNumParams ctx`;`k:num`;`crest:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`next:source_nest_state`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`]SOURCE_CHECKED_FIELDS_ORDINARY_READINGS) THEN
  ASM_REWRITE_TAC[]);;
let source_recursive_ctor_readings_theorems = [
 "SOURCE_CHECKED_CTOR_ORDINARY_READINGS",SOURCE_CHECKED_CTOR_ORDINARY_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE CTOR READINGS VERIFIED] %s\n%!" name)source_recursive_ctor_readings_theorems;;
