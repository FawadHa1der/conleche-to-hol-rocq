(* Source-only arbitrary-fuel accepted table fold. The original fixed-fuel
   and anyfuel sources are preserved. The induction carries native records,
   checking-to-current graded transfer, retained constructor readings, and
   both projection laws; it assumes full installed history only at the
   actual input. Every anyfuel specialization includes the current fuel.
   Uncompiled/unsealed; no common-fuel or semantic callback premise added. *)
(* Source-only same-statement table-fold invariant through the literal
   available-table proof. No intermediate full-history premise is added. *)
(* Source-only concrete invariant of each accepted table step. It keeps
   both semantic projection laws, native records, the actual constructor
   reading and checking-to-current graded transfer together. Intermediate
   table states are not assumed to have full installed history. *)
open Con_leche;;
open Source_context_exact;;
open Source_anyfuel_projection_available_pass_table_types_direct;;
open Source_projection_pass_table_fields;;
open Source_projection_table_step;;
open Source_basis_grading;;
open Source_nat_growth;;
open Source_declaration_checks;;
open Source_resolution_reading;;
open Source_resolution_lookup_growth;;
open Source_lambda;;
open Source_projection_install;;
open Source_block_table_invariant;;
let SOURCE_ANYFUEL_AVAILABLE_PASS_TABLE_STEP_INVARIANT_DIRECT = prove
 (`!S D priorval normalval base checkval cval mode anyFuel p isRec q ctx hs iws outs st ms ctors sortss fe out.
   SetTheory S /\ source_containerAvailableHistoryState S checkval(source_flattenEnv(source_passEnv q)) /\
   source_verifiedChecks mode /\
   GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv fe) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)base p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   D=source_recordedLfpData S priorval(source_flattenEnv base)ctx iws(source_passShape q)outs /\
   MEM(ms,ctors,sortss)(source_zip(source_bs_members(source_passShape q))
      (source_zip(source_passCtors q)(source_passSorts q))) /\
   source_lfpFormerRecord S D(source_flattenEnv fe)cval /\ source_lfpInjectionLaw S D /\
   source_lfpConstructorDomains S D(source_flattenEnv fe) /\ source_lfpTableShape D /\
   source_lfpCtorSyntax D(source_flattenEnv fe) /\ source_lfpCtorParameters S D cval(source_flattenEnv fe) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval(source_flattenEnv fe) /\
   source_projectionTypes S cval(source_flattenEnv fe) /\
   source_tableStep(source_passShape q)ms ctors sortss fe=INR out /\ source_blockLevelParams p /\
   source_nestRoot(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   source_retainedNames(source_recordedCtorReadings S priorval(source_flattenEnv base)normalval(source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))cval(source_flattenEnv fe) /\ source_projectionFields S cval(source_flattenEnv fe) ==>
   source_lfpFormerRecord S D(source_flattenEnv out)cval /\ source_lfpInjectionLaw S D /\
   source_lfpConstructorDomains S D(source_flattenEnv out) /\ source_lfpTableShape D /\
   source_lfpCtorSyntax D(source_flattenEnv out) /\ source_lfpCtorParameters S D cval(source_flattenEnv out) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval(source_flattenEnv out) /\
   source_retainedNames(source_recordedCtorReadings S priorval(source_flattenEnv base)normalval(source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))cval(source_flattenEnv out) /\
   GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv out) /\
   source_projectionTypes S cval(source_flattenEnv out) /\ source_projectionFields S cval(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lookupGrowth
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN MAP_EVERY X_GEN_TAC[`name:kname`;`ci:constant_info`] THEN DISCH_TAC THEN
    (source_context_tactic(fun local -> MP_TAC(SPEC `name:kname`(REWRITE_RULE[SOURCE_RETAINED_NAMES]
      (local `source_retainedNames(source_recordedCtorReadings S priorval(source_flattenEnv base)normalval(source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))cval(source_flattenEnv fe)`))))) THEN
    ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionTypes S cval(source_flattenEnv out)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`priorval:kname->(kname->num)->V`;`base:source_full_env`;
      `checkval:kname->(kname->num)->V`;`cval:kname->(kname->num)->V`;`mode:source_mode`;`anyFuel:num`;`p:source_block_shape`;
      `isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;
      `outs:((source_nest_kind list#kexpr)list)list`;`ms:source_member_shape`;`ctors:(constant_val#num)list`;
      `sortss:(klevel list)list`;`fe:source_full_env`;`out:source_full_env`]SOURCE_ANYFUEL_AVAILABLE_PASS_TABLE_STEP_TYPES_DIRECT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionFields S cval(source_flattenEnv out)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
      `iws:(kname->num)->num->num`;`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;
      `isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
      `cval:kname->(kname->num)->V`;`ms:source_member_shape`;`ctors:(constant_val#num)list`;
      `sortss:(klevel list)list`;`fe:source_full_env`;`out:source_full_env`]SOURCE_PASS_TABLE_STEP_FIELDS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`source_passShape q`;
    `ms:source_member_shape`;`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;
    `fe:source_full_env`;`out:source_full_env`]SOURCE_TABLE_STEP_NATIVE_TRANSFER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv out)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv fe`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_recordedCtorReadings S priorval(source_flattenEnv base)normalval(source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))cval(source_flattenEnv out)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN ASM_REWRITE_TAC[] THEN
    (source_context_tactic(fun local -> ACCEPT_TAC(REWRITE_RULE[SOURCE_RETAINED_NAMES]
      (local `source_retainedNames(source_recordedCtorReadings S priorval(source_flattenEnv base)normalval(source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))cval(source_flattenEnv fe)`))));ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_ANYFUEL_AVAILABLE_PASS_BLOCK_TABLE_INVARIANT_DIRECT = prove
 (`!entries S D priorval normalval base checkval cval mode anyFuel p isRec q ctx hs iws outs st fe out.
   SetTheory S /\ source_containerAvailableHistoryState S checkval(source_flattenEnv(source_passEnv q)) /\
   source_verifiedChecks mode /\
   GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv fe) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)base p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   D=source_recordedLfpData S priorval(source_flattenEnv base)ctx iws(source_passShape q)outs /\
   ALL(\entry. MEM entry(source_zip(source_bs_members(source_passShape q))
      (source_zip(source_passCtors q)(source_passSorts q))))entries /\
   source_lfpFormerRecord S D(source_flattenEnv fe)cval /\ source_lfpInjectionLaw S D /\
   source_lfpConstructorDomains S D(source_flattenEnv fe) /\ source_lfpTableShape D /\
   source_lfpCtorSyntax D(source_flattenEnv fe) /\ source_lfpCtorParameters S D cval(source_flattenEnv fe) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval(source_flattenEnv fe) /\
   source_projectionTypes S cval(source_flattenEnv fe) /\
   source_checkBlockTables(source_passShape q)entries fe=INR out /\ source_blockLevelParams p /\
   source_nestRoot(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   source_retainedNames(source_recordedCtorReadings S priorval(source_flattenEnv base)normalval(source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))cval(source_flattenEnv fe) /\ source_projectionFields S cval(source_flattenEnv fe) ==>
   source_lfpFormerRecord S D(source_flattenEnv out)cval /\ source_lfpInjectionLaw S D /\
   source_lfpConstructorDomains S D(source_flattenEnv out) /\ source_lfpTableShape D /\
   source_lfpCtorSyntax D(source_flattenEnv out) /\ source_lfpCtorParameters S D cval(source_flattenEnv out) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval(source_flattenEnv out) /\
   source_retainedNames(source_recordedCtorReadings S priorval(source_flattenEnv base)normalval(source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))cval(source_flattenEnv out) /\
   GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv out) /\
   source_projectionTypes S cval(source_flattenEnv out) /\ source_projectionFields S cval(source_flattenEnv out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "tableIH") THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,
    `h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC[`ms:source_member_shape`;`ctors:(constant_val#num)list`;`sortss:(klevel list)list`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkBlockTables(source_passShape q)(CONS(ms,ctors,sortss)t)fe=INR out` THEN
  REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
    `base:source_full_env`;`checkval:kname->(kname->num)->V`;`cval:kname->(kname->num)->V`;`mode:source_mode`;`anyFuel:num`;
    `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
    `ms:source_member_shape`;`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;`fe:source_full_env`;`mid:source_full_env`]
    SOURCE_ANYFUEL_AVAILABLE_PASS_TABLE_STEP_INVARIANT_DIRECT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  USE_THEN "tableIH"(MP_TAC o SPECL[`S:st_ops`;`D:source_lfp_datum`;`priorval:kname->(kname->num)->V`;
    `normalval:kname->(kname->num)->V`;`base:source_full_env`;`checkval:kname->(kname->num)->V`;
    `cval:kname->(kname->num)->V`;`mode:source_mode`;`anyFuel:num`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;
    `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;`mid:source_full_env`;`out:source_full_env`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_anyfuel_projection_available_table_invariant_direct_theorems=[
 "SOURCE_ANYFUEL_AVAILABLE_PASS_TABLE_STEP_INVARIANT_DIRECT",SOURCE_ANYFUEL_AVAILABLE_PASS_TABLE_STEP_INVARIANT_DIRECT;
 "SOURCE_ANYFUEL_AVAILABLE_PASS_BLOCK_TABLE_INVARIANT_DIRECT",SOURCE_ANYFUEL_AVAILABLE_PASS_BLOCK_TABLE_INVARIANT_DIRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE AVAILABLE TABLE INVARIANT DIRECT VERIFIED] %s\n%!" name)source_anyfuel_projection_available_table_invariant_direct_theorems;;
