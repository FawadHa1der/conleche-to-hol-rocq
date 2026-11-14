(* Ordered successful constructor/root traversals carry ordinary-reading
   invariance at the exact normalized record positions used by the operator. *)
open Con_leche;;
open Source_constructor_semantic_rows;;
open Source_recursive_ctor_readings;;
let SOURCE_CTOR_ORDINARY_READING = new_definition
 `source_ctorOrdinaryReading S cval env phi d k(c:constant_val#num)(q:source_nest_kind list#kexpr) <=>
   source_ordinaryReadings S cval env phi k(\i. source_kindOrdinary(source_getDefault(FST q)i SourceOrdinary))0
     (source_readCtorFields d(SND c)(SND q))`;;
let SOURCE_CTORS_ORDINARY_READINGS = prove
 (`!cs ctx r checkEnv fuel prog k us ds names holes st outs st' S cval env phi.
   source_whnfFrames r checkEnv /\ LENGTH names=LENGTH holes /\ LENGTH(APPEND ds holes)=source_ctxNumParams ctx+k /\
   (!c. MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_boundVariables(APPEND ds holes) /\ source_hiAt ctx(LENGTH prog)=source_ctxNumParams ctx+k /\
   source_nestCtors ctx r checkEnv(\crest. source_nestPos r checkEnv ctx(fuel crest))prog(source_ctxNumParams ctx+k)us ds names holes cs st=
     INR(outs,st') ==>
   ALL2(source_ctorOrdinaryReading S cval env phi(source_ctxNumParams ctx+k)k)cs outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. ?rest s qs s'.
    source_nestCtors ctx r checkEnv(\crest. source_nestPos r checkEnv ctx((fuel:kexpr->num)crest))prog(source_ctxNumParams ctx+k)
      us ds names holes(CONS c rest)s=INR(CONS q qs,s')` THEN BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rest:(constant_val#num)list`
      (X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list`
        (X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))))) THEN
    REWRITE_TAC[SOURCE_CTOR_ORDINARY_READING] THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`fuel:kexpr->num`;
      `prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
      `FST(c:constant_val#num)`;`SND(c:constant_val#num)`;`rest:(constant_val#num)list`;`s:source_nest_state`;
      `FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`;`qs:(source_nest_kind list#kexpr)list`;
      `s':source_nest_state`;`k:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`]
      SOURCE_CHECKED_CTOR_ORDINARY_READINGS) THEN ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_ROOT_ORDINARY_READINGS = prove
 (`!css r checkEnv ctx holes st outs st' S cval env phi.
   source_whnfFrames r checkEnv /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   LENGTH holes=LENGTH(source_ctxNames ctx) /\ source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   (!cs c. MEM cs css /\ MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_nestRoot r checkEnv ctx holes css st=INR(outs,st') ==>
   ALL2(ALL2(source_ctorOrdinaryReading S cval env phi
    (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \os:(source_nest_kind list#kexpr)list. ?s s'.
    source_nestCtors ctx r checkEnv(\crest. source_nestPos r checkEnv ctx(source_whnfWalkFuel crest))[]
      (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs s=INR(os,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ROOT_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`os:(source_nest_kind list#kexpr)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))) THEN
    MATCH_MP_TAC SOURCE_CTORS_ORDINARY_READINGS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`checkEnv:kenv`;`source_whnfWalkFuel`;`[]:source_nest_hole list`;
      `MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`holes:kexpr list`;
      `s:source_nest_state`;`s':source_nest_state`] THEN
    ASM_REWRITE_TAC[LENGTH;SOURCE_HI_AT;ADD_CLAUSES;LENGTH_APPEND] THEN ASM_MESON_TAC[SOURCE_HI_AT;ADD_CLAUSES]]);;
let source_recursive_reading_rows_theorems = [
 "SOURCE_CTORS_ORDINARY_READINGS",SOURCE_CTORS_ORDINARY_READINGS;
 "SOURCE_ROOT_ORDINARY_READINGS",SOURCE_ROOT_ORDINARY_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE READING ROWS VERIFIED] %s\n%!" name)source_recursive_reading_rows_theorems;;
