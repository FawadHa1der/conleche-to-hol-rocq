(* Actual root and constructor list positions retain their prior-supported
   normalized fields throughout both source loops. *)
open Con_leche;;
open Source_resolution_ctor_checks;;
let SOURCE_NONREC_CTORS_FIELDS_RESOLVES = prove
 (`!cs support ctx r env fuel prog hi us ds names holes st outs st'.
   source_resolutionCalls support env r /\
   (!c. MEM c cs ==> source_piDomainsResolved support(cv_type(FST c)) /\ ~source_piDomsMentionAny names(cv_type(FST c))) /\
   ALL(source_constsResolve support)(APPEND ds holes) /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR(outs,st') ==>
   ALL2(\c q. ALL(source_constsResolve support)(source_readCtorFields hi(SND c)(SND q)))cs outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. ?rest s qs s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx((fuel:kexpr->num)crest))prog hi us ds names holes(CONS c rest)s=INR(CONS q qs,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rest:(constant_val#num)list`
      (X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list`
        (X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))))) THEN
    MP_TAC(SPECL[`support:kenv`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;
      `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
      `FST(c:constant_val#num)`;`SND(c:constant_val#num)`;`rest:(constant_val#num)list`;`s:source_nest_state`;
      `FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`;`qs:(source_nest_kind list#kexpr)list`;
      `s':source_nest_state`]SOURCE_NONREC_CTOR_FIELDS_RESOLVES) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_NONREC_ROOT_FIELDS_RESOLVES = prove
 (`!css support r env ctx holes st outs st'. source_resolutionCalls support env r /\
   (!cs c. MEM cs css /\ MEM c cs ==> source_piDomainsResolved support(cv_type(FST c)) /\
     ~source_piDomsMentionAny(source_ctxNames ctx)(cv_type(FST c))) /\
   ALL(source_constsResolve support)(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\ source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   ALL2(ALL2(\c q. ALL(source_constsResolve support)(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \os:(source_nest_kind list#kexpr)list. ?s s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
      (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs s=INR(os,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ROOT_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`os:(source_nest_kind list#kexpr)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))) THEN
    MATCH_MP_TAC SOURCE_NONREC_CTORS_FIELDS_RESOLVES THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`source_whnfWalkFuel`;`[]:source_nest_hole list`;
      `MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`holes:kexpr list`;`s:source_nest_state`;`s':source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_resolution_ctor_rows_theorems=[
 "SOURCE_NONREC_CTORS_FIELDS_RESOLVES",SOURCE_NONREC_CTORS_FIELDS_RESOLVES;
 "SOURCE_NONREC_ROOT_FIELDS_RESOLVES",SOURCE_NONREC_ROOT_FIELDS_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION CTOR ROWS VERIFIED] %s\n%!" name)source_resolution_ctor_rows_theorems;;
