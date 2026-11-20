(* Exact raw return-index readings survive every executed constructor
   normalization and the actual nested root loop. *)
open Con_leche;;
open Source_normal_crest_results;;
open Source_constructor_semantic_rows;;
let SOURCE_CTOR_RESULT_READING = new_definition
 `source_ctorResultReading hi us ds names holes(c:constant_val#num)(q:source_nest_kind list#kexpr) <=>
   ?crest. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest /\
    source_readCtorResults hi(SND c)(SND q)=source_readCtorResults hi(SND c)crest`;;
let SOURCE_VISITED_CTOR_RESULT_READING = prove
 (`!ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_whnfFrames r env /\
   (!crest. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
     source_frame hi crest) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   source_ctorResultReading hi us ds names holes(cv,nf)(ks,closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;
    `us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;
    `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[SOURCE_CTOR_RESULT_READING;FST;SND] THEN EXISTS_TAC `crest:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
    `prog:source_nest_hole list`;`hi:num`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
    `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`]SOURCE_NORMAL_CREST_RESULTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];MESON_TAC[]]);;
let SOURCE_NEST_CTORS_RESULT_READINGS = prove
 (`!cs ctx r env fuel prog hi us ds names holes st outs st'.
   source_whnfFrames r env /\
   (!c crest. MEM c cs /\
     source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest ==>
     source_frame hi crest) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR(outs,st') ==>
   ALL2(source_ctorResultReading hi us ds names holes)cs outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. ?rest s qs s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS c rest)s=INR(CONS q qs,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rest:(constant_val#num)list`
      (X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list`
        (X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))))) THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;
      `hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
      `FST(c:constant_val#num)`;`SND(c:constant_val#num)`;`rest:(constant_val#num)list`;`s:source_nest_state`;
      `FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`;`qs:(source_nest_kind list#kexpr)list`;
      `s':source_nest_state`]SOURCE_VISITED_CTOR_RESULT_READING) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_NEST_ROOT_RESULT_READINGS = prove
 (`!css r env ctx holes st outs st'. source_whnfFrames r env /\
   (!cs c crest. MEM cs css /\ MEM c cs /\
     source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
      (source_instantiateLevels(cv_lparams(FST c))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME crest ==>
     source_frame(source_hiAt ctx 0)crest) /\
   source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   ALL2(ALL2(source_ctorResultReading(source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
     (source_ctxParams ctx)(source_ctxNames ctx)holes))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \os:(source_nest_kind list#kexpr)list. ?s s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
      (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs s=INR(os,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ROOT_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`os:(source_nest_kind list#kexpr)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))) THEN
    MATCH_MP_TAC SOURCE_NEST_CTORS_RESULT_READINGS THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`source_whnfWalkFuel`;`[]:source_nest_hole list`;
      `s:source_nest_state`;`s':source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_ctor_result_readings_theorems=[
 "SOURCE_VISITED_CTOR_RESULT_READING",SOURCE_VISITED_CTOR_RESULT_READING;
 "SOURCE_NEST_CTORS_RESULT_READINGS",SOURCE_NEST_CTORS_RESULT_READINGS;
 "SOURCE_NEST_ROOT_RESULT_READINGS",SOURCE_NEST_ROOT_RESULT_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR RESULT READINGS VERIFIED] %s\n%!" name)source_ctor_result_readings_theorems;;
