(* The real block context builder obtains both the parameter context and
   the candidate member context from its actual stored former telescopes. *)
open Con_leche;;
open Source_block_bindings;;
open Source_block_crest;;
open Source_parameter_satisfaction;;
open Source_member_context;;
let SOURCE_BLOCK_PARAMETER_CONTEXT = prove
 (`!p cvs find ctx hs S cval env phi base values.
   source_blockNestCtx p cvs find=INR(ctx,hs) /\
   (!cv. source_nthOption cvs 0=SOME cv ==>
    source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
    GradedDenoted S cval env(cv_type cv)phi base /\
    ?fs rest. source_stripPis(source_bs_nP p)(cv_type cv)=SOME(fs,rest) /\
     source_spineFit S cval env phi base fs values) ==>
   source_boundVariables(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext(source_ctxParams ctx))phi(source_consValues values base)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
    GradedDenoted S cval env(cv_type cv)phi base /\
    ?fs rest. source_stripPis(source_bs_nP p)(cv_type cv)=SOME(fs,rest) /\ source_spineFit S cval env phi base fs values`
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CTXPARAMS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_OPEN_BINDINGS;PAIR];
    MP_TAC(SPECL[`source_bs_nP p`;`cv_type cv`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`;
     `fs:kexpr list`;`rest:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `base:num->V`;`values:V list`] SOURCE_OPENED_PARAMETERS_GSAT) THEN ASM_REWRITE_TAC[PAIR]]);;
let SOURCE_BLOCK_CANDIDATE_CONTEXT = prove
 (`!p cvs find ctx hs S cval env phi base values w ids iws X.
   SetTheory S /\ source_blockNestCtx p cvs find=INR(ctx,hs) /\
   (!cv. source_nthOption cvs 0=SOME cv ==>
    source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
    GradedDenoted S cval env(cv_type cv)phi base /\
    ?fs rest. source_stripPis(source_bs_nP p)(cv_type cv)=SOME(fs,rest) /\ source_spineFit S cval env phi base fs values) /\
   (!m cv caps. m<LENGTH(source_ctxNames ctx) /\
    source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
    ?opened tail fs s. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
     source_openPisAtFvars(source_ctxNumParams ctx)(cv_type cv)0=SOME(opened,tail) /\
     source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,source_mkPis(ids m)(ESort s)) /\
     source_gradedTy S cval env phi base(cv_type cv) /\
     source_spineFit S cval env phi base fs values /\ Level_eval phi s=w) /\
   c_inTupleSpace(st_core S)w(LENGTH(source_ctxNames ctx))
    (\j. source_fieldTower S cval env phi(source_consValues values base)(iws j)(ids j))X ==>
   GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_consValues(source_memberHoles S cval env phi(source_consValues values base)
      (LENGTH(source_ctxNames ctx))ids iws X)(source_consValues values base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext(source_ctxParams ctx))phi(source_consValues values base)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PARAMETER_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;`hs:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_MEMBER_CONTEXT_GSAT THEN EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY;SOURCE_BLOCK_NEST_CONTEXT_RUN]);;
let source_block_satisfaction_theorems = [
 "SOURCE_BLOCK_PARAMETER_CONTEXT",SOURCE_BLOCK_PARAMETER_CONTEXT;
 "SOURCE_BLOCK_CANDIDATE_CONTEXT",SOURCE_BLOCK_CANDIDATE_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK SATISFACTION VERIFIED] %s\n%!" name)source_block_satisfaction_theorems;;
