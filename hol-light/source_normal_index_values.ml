(* Domain normalization opens the return through original annotations.
   Closing either telescope therefore retains exactly the same index terms. *)
open Con_leche;;
open Source_crest_index_values;;
open Source_crest_field_reading;;
open Source_ctor_opened_tail;;
open Source_nest_frames;;
open Source_telescope_read;;
let SOURCE_OPENED_CTOR_RESULTS = prove
 (`!n e d fvs body. source_frame d e /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readCtorResults d n e=MAP(source_readAt(d+n))(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d(MAP source_fvarTypeD fvs)`;
   `source_readAt(d+n)body`]SOURCE_READ_CTOR_EXACT) THEN
  ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_OPEN_FIELDS_READING;SOURCE_READ_APP_ARGS] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];MESON_TAC[]]);;
let SOURCE_NEST_CTOR_RESULT_PRESERVED = prove
 (`!ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_whnfFrames r env /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)outs,st') ==>
   ?crest. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_readCtorResults hi nf closed=source_readCtorResults hi nf crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;
   `ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;
   `st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]
    SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
   (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_frame hi crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
     `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`]SOURCE_CREST_FRAME) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames hi nds /\ source_frame(hi+nf)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
     `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
     `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `?fvs. source_openPisAtFvars nf crest hi=SOME(fvs,body)` (X_CHOOSE_TAC `fvs:kexpr list`) THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_OPENED_TAIL;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt hi closed=source_mkPis(source_readFields hi nds)(source_readAt(hi+nf)body)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL[`nds:kexpr list`;`hi:num`;`body:kexpr`]SOURCE_READ_CLOSE_TELESCOPE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `crest:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`hi:num`;`nf:num`;`closed:kexpr`;`source_readFields hi nds`;`source_readAt(hi+nf)body`]
   SOURCE_READ_CTOR_EXACT) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;SOURCE_READ_APP_ARGS] THEN
  MP_TAC(SPECL[`nf:num`;`crest:kexpr`;`hi:num`;`fvs:kexpr list`;`body:kexpr`]SOURCE_OPENED_CTOR_RESULTS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_normal_index_values_theorems=[
 "SOURCE_OPENED_CTOR_RESULTS",SOURCE_OPENED_CTOR_RESULTS;
 "SOURCE_NEST_CTOR_RESULT_PRESERVED",SOURCE_NEST_CTOR_RESULT_PRESERVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NORMAL INDEX VALUES VERIFIED] %s\n%!" name)source_normal_index_values_theorems;;
