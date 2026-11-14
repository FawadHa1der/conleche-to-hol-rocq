(* Stored normalized field selection preserves the exact source constructor
   and one fixed raw crest, before all universe and candidate valuations. *)
open Con_leche;;
open Source_ctor_domain_reading;;
open Source_recursive_reading_table;;
let SOURCE_RECORDED_DOMAIN_READING_AT = prove
 (`!S cval env ctx hs p outs m j fs.
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   (!phi. ALL2(ALL2(source_ctorDomainReading S cval env phi(source_hiAt ctx 0)
      (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs))
      (MAP source_ms_ctors(source_bs_members p))outs) /\
   source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   ?c q. source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME c /\
    source_nthOption(source_getDefault outs m[])j=SOME q /\
    fs=source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q) /\
    (!phi. source_ctorDomainReading S cval env phi(source_hiAt ctx 0)
      (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs c q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_ctorFields(source_hiAt ctx 0)
    (source_ms_ctors(source_blockMemberAt p m))(source_getDefault outs m[]))j=SOME fs` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_recordedFields ctx p outs m)j=SOME fs` THEN
    REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;
     EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`);SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
   `source_hiAt ctx 0`;`j:num`;`fs:kexpr list`]SOURCE_CTOR_FIELDS_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `phi:kname->num` THEN MATCH_MP_TAC SOURCE_ALL2_NTH THEN
  MAP_EVERY EXISTS_TAC[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
   `j:num`] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_RECORDED_DOMAIN_FIELDS = prove
 (`!S cval env ctx hs p outs m j fs.
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   (!phi. ALL2(ALL2(source_ctorDomainReading S cval env phi(source_hiAt ctx 0)
      (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs))
      (MAP source_ms_ctors(source_bs_members p))outs) /\
   source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   ?c q crest. source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME c /\
    source_nthOption(source_getDefault outs m[])j=SOME q /\
    fs=source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q) /\
    source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs
      (source_instantiateLevels(cv_lparams(FST c))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME crest /\
    (?fvs result. source_openPisAtFvars(SND c)crest(source_hiAt ctx 0)=SOME(fvs,result)) /\
    (!phi rho fvs result. GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)hs))phi rho /\
      source_openPisAtFvars(SND c)crest(source_hiAt ctx 0)=SOME(fvs,result) ==>
      source_fieldsEqual S cval env phi rho fs(source_readFields(source_hiAt ctx 0)(MAP source_fvarTypeD fvs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;
   `p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`;`fs:kexpr list`]
   SOURCE_RECORDED_DOMAIN_READING_AT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_ctorDomainReading S cval env(\n:kname. 0)(source_hiAt ctx 0)
    (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs c q` MP_TAC THENL
   [ASM_REWRITE_TAC[];REWRITE_TAC[SOURCE_CTOR_DOMAIN_READING]] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`;`crest:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`rho:num->V`;`vs:kexpr list`;`tail:kexpr`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctorDomainReading S cval env phi(source_hiAt ctx 0)
    (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs c q` MP_TAC THENL
   [ASM_REWRITE_TAC[];REWRITE_TAC[SOURCE_CTOR_DOMAIN_READING]] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `actual:kexpr=crest` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ASM_MESON_TAC[]]);;
let source_recorded_domain_selection_theorems=[
 "SOURCE_RECORDED_DOMAIN_READING_AT",SOURCE_RECORDED_DOMAIN_READING_AT;
 "SOURCE_RECORDED_DOMAIN_FIELDS",SOURCE_RECORDED_DOMAIN_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED DOMAIN SELECTION VERIFIED] %s\n%!" name)source_recorded_domain_selection_theorems;;
