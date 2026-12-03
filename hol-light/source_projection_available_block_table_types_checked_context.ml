(* Source-only checked-context integration. Original HOL quotations are
   unchanged; explicit premises come from the actual local context.
   No compiler/kernel execution or endpoint closure is claimed. *)
(* Source-only connection through concrete static/table input proofs.
   All HOL quotations are unchanged. This derivative is uncompiled/unsealed. *)
(* This variant consumes the available history of the actual temporary
   former environment. Its core service is derived internally; the sealed
   full-history predecessor remains unchanged. *)
(* The actual table fold consumes only rows of the accepted pass.  Its
   induction carries native records and graded transfer, and derives each
   new row's typing from the literal constructor check. *)
open Con_leche;;
open Source_context_exact;;
open Source_projection_install;;
open Source_lambda;;
open Source_nat_growth;;
open Source_projection_available_pass_table_types_checked_context;;
open Source_projection_table_step;;
open Source_block_table_invariant;;
open Source_basis_grading;;
open Source_resolution_lookup_growth;;
let SOURCE_AVAILABLE_PASS_BLOCK_TABLE_TYPES_CHECKED_CONTEXT = prove
 (`!entries S D priorval base checkval cval mode p isRec q ctx hs iws outs fe out.
   SetTheory S /\ source_containerAvailableHistoryState S checkval(source_flattenEnv(source_passEnv q)) /\
   source_verifiedChecks mode /\
   GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv fe) /\
   source_checkBlockPass(source_core mode)base p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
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
   source_lookupGrowth
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_flattenEnv fe) /\
   source_projectionTypes S cval(source_flattenEnv fe) /\
   source_checkBlockTables(source_passShape q)entries fe=INR out ==>
   source_projectionTypes S cval(source_flattenEnv out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,
    `h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC[`ms:source_member_shape`;`ctors:(constant_val#num)list`;`sortss:(klevel list)list`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkBlockTables(source_passShape q)(CONS(ms,ctors,sortss)t)fe=INR out` THEN
  REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_projectionTypes S cval(source_flattenEnv mid)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`priorval:kname->(kname->num)->V`;`base:source_full_env`;
      `checkval:kname->(kname->num)->V`;`cval:kname->(kname->num)->V`;`mode:source_mode`;`p:source_block_shape`;
      `isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;
      `outs:((source_nest_kind list#kexpr)list)list`;`ms:source_member_shape`;`ctors:(constant_val#num)list`;
      `sortss:(klevel list)list`;`fe:source_full_env`;`mid:source_full_env`]SOURCE_AVAILABLE_PASS_TABLE_STEP_TYPES_CHECKED_CONTEXT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`source_passShape q`;
    `ms:source_member_shape`;`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;
    `fe:source_full_env`;`mid:source_full_env`]SOURCE_TABLE_STEP_NATIVE_TRANSFER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv mid)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv fe`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_flattenEnv mid)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_lookupGrowth
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_flattenEnv fe)` THEN REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`D:source_lfp_datum`;`priorval:kname->(kname->num)->V`;
    `base:source_full_env`;`checkval:kname->(kname->num)->V`;`cval:kname->(kname->num)->V`;`mode:source_mode`;
    `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`mid:source_full_env`;`out:source_full_env`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_projection_available_block_table_types_checked_context_theorems=["SOURCE_AVAILABLE_PASS_BLOCK_TABLE_TYPES_CHECKED_CONTEXT",SOURCE_AVAILABLE_PASS_BLOCK_TABLE_TYPES_CHECKED_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION BLOCK TABLE TYPES VERIFIED] %s\n%!" name)source_projection_available_block_table_types_checked_context_theorems;;
