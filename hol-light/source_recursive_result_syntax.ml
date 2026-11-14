(* The successful return guard excludes recursive holes in result indices.
   This fact is independent of the kinds of normalized constructor fields. *)
open Con_leche;;
open Source_ordinary_ctor;;
open Source_ctor_output;;
open Source_telescope_read;;
open Source_constructor_reading_parts;;
let SOURCE_CHECKED_RECURSIVE_RESULTS_CLOSED = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st'.
   source_whnfFrames r env /\ source_frame(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_hiAt ctx(LENGTH prog)<=base+j /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs body) ==>
   ALL(source_noHoles(source_afterHoles(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))
    (source_readFields(base+j)nds)))(MAP(source_readAt(base+j+n))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(base+j+n)body` ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
     `base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;
     `body:kexpr`;`st':source_nest_state`] SOURCE_NEST_FIELDS_FRAMES) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_AFTER_CLOSED_HOLES;SOURCE_READ_FIELDS_LENGTH] THEN
  MP_TAC(SPECL[`base+j+n`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
    `body:kexpr`] SOURCE_FRAMED_RETURN_CLOSED) THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD_ASSOC]);;
let SOURCE_ACCEPTED_RECURSIVE_RESULTS = prove
 (`!ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_whnfFrames r env /\ hi=source_hiAt ctx(LENGTH prog) /\
   (!crest. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
      source_frame hi crest) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   ALL(source_noHoles(source_afterHoles(source_closedHoles hi(source_ctxNumParams ctx)hi)
     (source_readCtorFields hi nf closed)))(source_readCtorResults hi nf closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;
    `us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;
    `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`] SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_frame hi crest` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames hi nds /\ source_frame(hi+nf)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
      `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`] SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt hi closed=source_mkPis(source_readFields hi nds)(source_readAt(hi+nf)body)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL[`nds:kexpr list`;`hi:num`;`body:kexpr`] SOURCE_READ_CLOSE_TELESCOPE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`hi:num`;`nf:num`;`closed:kexpr`;`source_readFields hi nds`;`source_readAt(hi+nf)body`]SOURCE_READ_CTOR_EXACT) THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;SOURCE_READ_APP_ARGS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
    `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
    `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`] SOURCE_CHECKED_RECURSIVE_RESULTS_CLOSED) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL] THEN ASM_MESON_TAC[]);;
let source_recursive_result_syntax_theorems = [
 "SOURCE_CHECKED_RECURSIVE_RESULTS_CLOSED",SOURCE_CHECKED_RECURSIVE_RESULTS_CLOSED;
 "SOURCE_ACCEPTED_RECURSIVE_RESULTS",SOURCE_ACCEPTED_RECURSIVE_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE RESULT SYNTAX VERIFIED] %s\n%!" name)source_recursive_result_syntax_theorems;;
