(* The actual former signatures supply prior-supported parameter variables
   and member-hole annotations, even though their assigned values are new. *)
open Con_leche;;
open Source_resolution_pullback;;
let SOURCE_OPEN_PIS_RESOLVES = prove
 (`!n e support i fvs body. source_constsResolve support e /\ source_openPisAtFvars n e i=SOME(fvs,body) ==>
   ALL(source_constsResolve support)fvs /\ source_constsResolve support body`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_CONSTS_RESOLVE;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_constsResolve support(source_inst1(EFVar i a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(FST(q:kexpr list#kexpr)) /\ source_constsResolve support(SND q)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PAIR];
    RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[ALL;SOURCE_CONSTS_RESOLVE]]);;
let SOURCE_NEST_HOLES_RESOLVES = prove
 (`!support ctx hs. ALL(source_constsResolve support)(source_ctxParams ctx) /\
   (!n cv caps. source_ctxFind ctx n=SOME(CIIndAll cv caps) ==> source_constsResolve support(cv_type cv)) /\
   source_nestHoles ctx=SOME hs ==> ALL(source_constsResolve support)hs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_HOLES_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`hs:kexpr list`;`i:num`]SOURCE_HOLE_ANNOTATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `EL i(hs:kexpr list)=EFVar(source_ctxNumParams ctx+i)ty` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN ASM_MESON_TAC[SOURCE_INST_PIS_RESOLVES]]);;
let SOURCE_BLOCK_CONTEXT_RESOLVES = prove
 (`!support p cvs find ctx hs. ALL(\cv. source_constsResolve support(cv_type cv))cvs /\
   (!n cv caps. find n=SOME(CIIndAll cv caps) ==> source_constsResolve support(cv_type cv)) /\
   source_blockNestCtx p cvs find=INR(ctx,hs) ==> ALL(source_constsResolve support)(APPEND(source_ctxParams ctx)hs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve support(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(FST(q:kexpr list#kexpr))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_RESOLVES;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(source_ctxParams ctx)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CTXPARAMS];ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL_APPEND] THEN MATCH_MP_TAC SOURCE_NEST_HOLES_RESOLVES THEN EXISTS_TAC `ctx:source_nest_ctx` THEN
  ASM_REWRITE_TAC[SOURCE_CTXFIND]);;
let SOURCE_ACCEPTED_BLOCK_CONTEXT_RESOLVES = prove
 (`!r support p isRec out cvs p1 ctx hs. source_storedResolved support support /\
   source_checkBlockInds r support p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   ALL(source_constsResolve support)(APPEND(source_ctxParams ctx)hs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_CONTEXT_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_TYPES_RESOLVED];
    SUBGOAL_THEN `source_storedResolved support out` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_STORED_RESOLVED_LOOKUP;SOURCE_INFO_FORMER_RESOLVED]]);;
let source_resolution_context_theorems=[
 "SOURCE_OPEN_PIS_RESOLVES",SOURCE_OPEN_PIS_RESOLVES;
 "SOURCE_NEST_HOLES_RESOLVES",SOURCE_NEST_HOLES_RESOLVES;
 "SOURCE_BLOCK_CONTEXT_RESOLVES",SOURCE_BLOCK_CONTEXT_RESOLVES;
 "SOURCE_ACCEPTED_BLOCK_CONTEXT_RESOLVES",SOURCE_ACCEPTED_BLOCK_CONTEXT_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION CONTEXT VERIFIED] %s\n%!" name)source_resolution_context_theorems;;
