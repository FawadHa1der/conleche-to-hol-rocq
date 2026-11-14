(* Ordered constructor/root execution preserves exact raw-domain readings
   for every retained normalized row, with no semantic row-selection oracle. *)
open Con_leche;;
open Source_constructor_semantic_rows;;
open Source_ctor_domain_reading;;
let SOURCE_CTORS_DOMAIN_READINGS = prove
 (`!cs S cval env phi ctx r fuel prog hi us ds names holes st outs st'.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   (!c. MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=
     INR(outs,st') ==>
   ALL2(source_ctorDomainReading S cval env phi hi us ds names holes)cs outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. ?rest s qs s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx((fuel:kexpr->num)crest))prog hi
      us ds names holes(CONS c rest)s=INR(CONS q qs,s')` THEN BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rest:(constant_val#num)list`
      (X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list`
        (X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))))) THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;
      `env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;
      `holes:kexpr list`;`FST(c:constant_val#num)`;`SND(c:constant_val#num)`;`rest:(constant_val#num)list`;
      `s:source_nest_state`;`FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`;
      `qs:(source_nest_kind list#kexpr)list`;`s':source_nest_state`]SOURCE_VISITED_CTOR_DOMAIN_READING) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_ROOT_DOMAIN_READINGS = prove
 (`!css S cval env phi r ctx holes st outs st'.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\ LENGTH holes=LENGTH(source_ctxNames ctx) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   (!cs c. MEM cs css /\ MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   ALL2(ALL2(source_ctorDomainReading S cval env phi(source_hiAt ctx 0)
    (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \os:(source_nest_kind list#kexpr)list. ?s s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
      (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs s=INR(os,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ROOT_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`os:(source_nest_kind list#kexpr)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))) THEN
    MATCH_MP_TAC SOURCE_CTORS_DOMAIN_READINGS THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`source_whnfWalkFuel`;`[]:source_nest_hole list`;
      `s:source_nest_state`;`s':source_nest_state`] THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;LENGTH_APPEND] THEN ASM_MESON_TAC[]]);;
let source_ctor_domain_rows_theorems=[
 "SOURCE_CTORS_DOMAIN_READINGS",SOURCE_CTORS_DOMAIN_READINGS;
 "SOURCE_ROOT_DOMAIN_READINGS",SOURCE_ROOT_DOMAIN_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR DOMAIN ROWS VERIFIED] %s\n%!" name)source_ctor_domain_rows_theorems;;
