(* Source-only arbitrary-fuel accepted table fold. The original fixed-fuel
   and anyfuel sources are preserved. The induction carries native records,
   checking-to-current graded transfer, retained constructor readings, and
   both projection laws; it assumes full installed history only at the
   actual input. Every anyfuel specialization includes the current fuel.
   Uncompiled/unsealed; no common-fuel or semantic callback premise added. *)
(* Source-only same-statement pass-table connection to the literal-table
   body. Both current constant lookups are transported by the exact local
   source_lookupGrowth theorem and actual row metadata. Uncompiled/unsealed. *)
(* Source-only checked-context integration. Original HOL quotations are
   unchanged; explicit premises come from the actual local context.
   No compiler/kernel execution or endpoint closure is claimed. *)
(* Source-only connection through concrete static/table input proofs.
   All HOL quotations are unchanged. This derivative is uncompiled/unsealed. *)
(* This variant consumes the available history of the actual temporary
   former environment. Its core service is derived internally; the sealed
   full-history predecessor remains unchanged. *)
(* Every table-producing step of the accepted pass is typed from its
   actual checked row and the current native carrier records. *)
open Con_leche;;
open Source_context_exact;;
open Source_nat_growth;;
open Source_projection_pass_row_metadata;;
open Source_projection_table_step;;
open Source_anyfuel_projection_available_table_types_direct;;
open Source_resolution_lookup_growth;;
let SOURCE_ANYFUEL_AVAILABLE_PASS_TABLE_STEP_TYPES_DIRECT = prove
 (`!S D priorval base checkval cval mode anyFuel p isRec q ctx hs iws outs ms ctors sortss fe out.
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
   source_lookupGrowth
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_flattenEnv fe) /\
   source_projectionTypes S cval(source_flattenEnv fe) /\
   source_tableStep(source_passShape q)ms ctors sortss fe=INR out ==>
   source_projectionTypes S cval(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;`source_passShape q`;
    `ms:source_member_shape`;`fe:source_full_env`;`out:source_full_env`]SOURCE_TABLE_STEP_EXACT_EFFECT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `sorts:klevel list` STRIP_ASSUME_TAC)))) THENL
   [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`base:source_full_env`;
    `source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`D:source_lfp_datum`;
    `ms:source_member_shape`;`cv:constant_val`;`nf:num`;`sorts:klevel list`]SOURCE_PASS_TABLE_ROW_METADATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `fcv:constant_val`(X_CHOOSE_THEN `cvTa:constant_val` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `Env_find(source_flattenEnv fe)(cv_name(source_ms_cvT ms))=
      SOME(CIIndAll fcv(source_blockCapsAt(source_passShape q)m isRec)) /\
    Env_find(source_flattenEnv fe)(cv_name cv)=SOME(CICtor cv(source_bs_nP(source_passShape q))nf)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    (source_context_tactic(fun source_assumption -> MATCH_MP_TAC(REWRITE_RULE[SOURCE_LOOKUP_GROWTH]
      (source_assumption `source_lookupGrowth
        (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
        (source_flattenEnv fe)`)))) THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`checkval:kname->(kname->num)->V`;
    `source_flattenEnv(source_passEnv q)`;`cval:kname->(kname->num)->V`;`mode:source_mode`;`anyFuel:num`;
    `source_flattenEnv(source_passEnv q)`;`cv_name(source_ms_cvT ms)`;`source_blockLps(source_passShape q)`;
    `source_bs_nP(source_passShape q)`;`source_ms_nIdx ms`;`source_bs_resSort(source_passShape q)`;
    `source_bs_isProp(source_passShape q)`;`source_bs_large(source_passShape q)`;`cv:constant_val`;`nf:num`;
    `cvTa:constant_val`;`(cv:constant_val,sorts:klevel list)`;`m:num`;`fcv:constant_val`;
    `source_blockCapsAt(source_passShape q)m isRec`;`cv_name cv`;`fe:source_full_env`;`out:source_full_env`]
    SOURCE_ANYFUEL_AVAILABLE_TABLE_TYPES_DIRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SND];REWRITE_TAC[]]);;
let source_anyfuel_projection_available_pass_table_types_direct_theorems=["SOURCE_ANYFUEL_AVAILABLE_PASS_TABLE_STEP_TYPES_DIRECT",SOURCE_ANYFUEL_AVAILABLE_PASS_TABLE_STEP_TYPES_DIRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE AVAILABLE PASS TABLE DIRECT VERIFIED] %s\n%!" name)source_anyfuel_projection_available_pass_table_types_direct_theorems;;
