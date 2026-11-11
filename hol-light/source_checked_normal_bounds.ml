(* Universe bounds come from the actual post-normalization installer pass.
   Reopened annotation syntax is transported back to the retained fields. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_semantic_services;;
open Source_nest_records;;
open Source_nest_root;;
open Source_hole_telescope;;
open Source_field_frames;;
open Source_positivity_frames;;
open Source_type_context;;
open Source_normal_context;;
open Source_field_checked;;
open Source_open_field_bounds;;
open Source_reopened_fields;;
let SOURCE_ABS_CTOR_SORTS_HEAD = prove
 (`!r env ctx cv nf cs ks closed outs.
   source_checkAbsCtorSorts r env ctx(CONS(cv,nf)cs)(CONS(ks,closed)outs)=INR T ==>
   ?fvs body us. source_exprParams(source_ctxLps ctx)closed /\
    source_openPisAtFvars nf closed(source_hiAt ctx 0)=SOME(fvs,body) /\
    source_checkStructFieldSortsI r env(uc_equiv(source_ctxSort ctx)LZero=SOME T)F(source_ctxSort ctx)
      (source_hiAt ctx 0)fvs[]nf=INR us`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;
    SOURCE_UNWRAP_RUN;FST;SND] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_REOPENED_CHECKED_BOUND = prove
 (`!S cval env phi r ctx cv nf cs ks fs body outs rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(source_hiAt ctx 0)(source_closeTelescope fs(source_hiAt ctx 0)body) /\
   source_rawFieldFrames(source_hiAt ctx 0)fs /\ source_frame(source_hiAt ctx 0+LENGTH fs)body /\
   nf=LENGTH fs /\ ~(Level_eval phi(source_ctxSort ctx)=0) /\
   source_checkAbsCtorSorts r env ctx(CONS(cv,nf)cs)
    (CONS(ks,source_closeTelescope fs(source_hiAt ctx 0)body)outs)=INR T ==>
   source_fieldBounds S cval env phi rho(Level_eval phi(source_ctxSort ctx))(source_readFields(source_hiAt ctx 0)fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`cv:constant_val`;`nf:num`;
    `cs:(constant_val#num)list`;`ks:source_nest_kind list`;`source_closeTelescope fs(source_hiAt ctx 0)body`;
    `outs:(source_nest_kind list#kexpr)list`] SOURCE_ABS_CTOR_SORTS_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`
    (X_CHOOSE_THEN `us:klevel list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(uc_equiv(source_ctxSort ctx)LZero=SOME T)` ASSUME_TAC THENL
   [ASM_MESON_TAC[UC_EQUIV_SOUND;LEVEL_EVAL];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EQF_INTRO(ASSUME `~(uc_equiv(source_ctxSort ctx)LZero=SOME T)`)] ) THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_fieldChecked r env(source_hiAt ctx 0)(source_ctxSort ctx)fvs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_SORTS_CHECKED THEN MAP_EVERY EXISTS_TAC[`F`;`[]:kexpr list`;`us:klevel list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`source_hiAt ctx 0`;`body:kexpr`;`fvs:kexpr list`;`rest:kexpr`]
    SOURCE_REOPENED_FIELDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nf:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`source_closeTelescope fs(source_hiAt ctx 0)body`;`source_hiAt ctx 0`;`fvs:kexpr list`;
    `rest:kexpr`;`source_ctxSort ctx`;`rho:num->V`] SOURCE_OPEN_FIELDS_BOUNDS) THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_NORMAL_FIELDS_BOUND = prove
 (`!S cval env phi r ctx fuel prog nf crest st ks fs body st' cv cs outs rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(source_hiAt ctx 0)crest /\
   source_nestFields(source_nestPos r env ctx fuel)prog(source_hiAt ctx 0)nf 0 crest st=INR(ks,(fs,(body,st'))) /\
   ~(Level_eval phi(source_ctxSort ctx)=0) /\
   source_checkAbsCtorSorts r env ctx(CONS(cv,nf)cs)
    (CONS(ks,source_closeTelescope fs(source_hiAt ctx 0)body)outs)=INR T ==>
   source_fieldBounds S cval env phi rho(Level_eval phi(source_ctxSort ctx))(source_readFields(source_hiAt ctx 0)fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(source_hiAt ctx 0)crest /\ source_whnfFrames r env /\ LENGTH(fs:kexpr list)=nf`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE;SOURCE_CALLS_WHNF_FRAMES;SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
    `source_hiAt ctx 0`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`fs:kexpr list`;
    `body:kexpr`;`st':source_nest_state`] SOURCE_NEST_FIELDS_FRAMES) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nf:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`source_hiAt ctx 0`;`0`;
    `crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`fs:kexpr list`;`body:kexpr`;
    `st':source_nest_state`;`rho:num->V`] SOURCE_NORMAL_CLOSED_CONTEXT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_REOPENED_CHECKED_BOUND THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;
    `ks:source_nest_kind list`;`body:kexpr`;`outs:(source_nest_kind list#kexpr)list`] THEN ASM_REWRITE_TAC[]);;
let source_checked_normal_bounds_theorems = [
 "SOURCE_ABS_CTOR_SORTS_HEAD",SOURCE_ABS_CTOR_SORTS_HEAD;
 "SOURCE_REOPENED_CHECKED_BOUND",SOURCE_REOPENED_CHECKED_BOUND;
 "SOURCE_CHECKED_NORMAL_FIELDS_BOUND",SOURCE_CHECKED_NORMAL_FIELDS_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CHECKED NORMAL BOUNDS VERIFIED] %s\n%!" name)source_checked_normal_bounds_theorems;;
