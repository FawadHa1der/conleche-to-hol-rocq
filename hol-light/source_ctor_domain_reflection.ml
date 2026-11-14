(* Executed domain readings reflect to the frozen prior model using actual
   name support and graded environment growth. No checker soundness in the
   frozen environment is presumed. *)
open Con_leche;;
open Source_ctor_domain_reading;;
open Source_field_reading_transfer;;
open Source_resolution_context;;
open Source_resolution_record;;
open Source_former_context_transfer;;
let SOURCE_RESOLVE_FVAR_DOMAIN = prove
 (`!e env. source_constsResolve env e ==> source_constsResolve env(source_fvarTypeD e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FVAR_TYPE;SOURCE_CONSTS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_RESOLVE_OPENED_FIELD_READINGS = prove
 (`!n e env d fvs result. source_constsResolve env e /\
   source_openPisAtFvars n e d=SOME(fvs,result) ==>
   ALL(source_constsResolve env)(source_readFields d(MAP source_fvarTypeD fvs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RESOLVE_READ_FIELDS THEN
  REWRITE_TAC[ALL_MAP;o_DEF] THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)fvs` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_RESOLVES];
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_RESOLVE_FVAR_DOMAIN]]);;
let SOURCE_CTOR_DOMAIN_REFLECTED = prove
 (`!S cval env next out phi hi us ds names holes c q.
   source_retainedNames cval env next out /\ GradedTransfer S cval env next out /\
   source_constsResolve env(SND(q:source_nest_kind list#kexpr)) /\
   (!crest. source_nestCrest names us ds holes
     (source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest ==>
     source_constsResolve env crest) /\
   source_ctorDomainReading S next out phi hi us ds names holes c q ==>
   source_ctorDomainReading S cval env phi hi us ds names holes c q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_ctorDomainReading S next out phi hi us ds names holes c q` THEN
  REWRITE_TAC[SOURCE_CTOR_DOMAIN_READING] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `crest:kexpr` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`vars:kexpr list`;`tail:kexpr`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GSat S next out(source_variableContext(APPEND ds holes))phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GSAT_GRADED_TRANSFER THEN MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fieldsEqual S next out phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))
   (source_readFields hi(MAP source_fvarTypeD vars))` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr))`;
   `source_readFields hi(MAP source_fvarTypeD vars)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
   `next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_RESOLVED_FIELDS_EQUAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_READ_CTOR_FIELDS_RESOLVES THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_RESOLVE_OPENED_FIELD_READINGS THEN
      MAP_EVERY EXISTS_TAC[`SND(c:constant_val#num)`;`crest:kexpr`;`tail:kexpr`] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[]]);;
let source_ctor_domain_reflection_theorems=[
 "SOURCE_RESOLVE_FVAR_DOMAIN",SOURCE_RESOLVE_FVAR_DOMAIN;
 "SOURCE_RESOLVE_OPENED_FIELD_READINGS",SOURCE_RESOLVE_OPENED_FIELD_READINGS;
 "SOURCE_CTOR_DOMAIN_REFLECTED",SOURCE_CTOR_DOMAIN_REFLECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR DOMAIN REFLECTION VERIFIED] %s\n%!" name)source_ctor_domain_reflection_theorems;;
