(* Source-only checked-context integration. Original HOL quotations are
   unchanged; explicit premises come from the actual local context.
   No compiler/kernel execution or endpoint closure is claimed. *)
(* Source-only connection through concrete static/table input proofs.
   All HOL quotations are unchanged. This derivative is uncompiled/unsealed. *)
(* This variant consumes the available history of the actual temporary
   former environment. Its core service is derived internally; the sealed
   full-history predecessor remains unchanged. *)
(* Complete table-phase composition for an actual accepted block.  The
   pretable native history and current datum come from constructor and
   recursor installation.  New entry typing and field equations are
   derived here from the same pass, checks and retained readings. *)
open Con_leche;;
open Source_context_exact;;
open Source_projection_installed_datum_exact;;
open Source_projection_available_block_table_types_checked_context;;
open Source_projection_pass_table_fields;;
open Source_projection_table_history;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_structure_invariant;;
open Source_resolution_reading;;
open Source_nat_growth;;
open Source_declaration_checks;;
open Source_full_table_names;;
open Source_full_scope;;
let SOURCE_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY_CHECKED_CONTEXT = prove
 (`!S D priorval normalval checkval cval mode pins ds base p isRec q ctx hs iws outs st blocks fe out.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\ MEM D blocks /\
   source_containerAvailableHistoryState S checkval(source_flattenEnv(source_passEnv q)) /\ source_verifiedChecks mode /\
   GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv fe) /\
   source_checkBlockPass(source_core mode)base p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   source_nestRoot(source_core mode)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   D=source_recordedLfpData S priorval(source_flattenEnv base)ctx iws(source_passShape q)outs /\
   source_retainedNames
    (source_recordedCtorReadings S priorval(source_flattenEnv base)normalval
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))cval(source_flattenEnv fe) /\
   source_checkBlockTables(source_passShape q)
    (source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q)))fe=INR out /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)cval blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv fe`;`cval:kname->(kname->num)->V`;
    `blocks:source_lfp_datum list`;`D:source_lfp_datum`]SOURCE_INSTALLED_PROJECTION_DATUM_EXACT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `source_projectionTypes S cval(source_flattenEnv fe) /\
    source_projectionFields S cval(source_flattenEnv fe)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_CONTAINER_HISTORY_STATE;SOURCE_STRUCTURE_LAWS];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionTypes S cval(source_flattenEnv out)` ASSUME_TAC THENL
   [MP_TAC(SPECL[
      `source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q))`;
      `S:st_ops`;`D:source_lfp_datum`;`priorval:kname->(kname->num)->V`;`base:source_full_env`;
      `checkval:kname->(kname->num)->V`;`cval:kname->(kname->num)->V`;`mode:source_mode`;
      `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;
      `fe:source_full_env`;`out:source_full_env`]SOURCE_AVAILABLE_PASS_BLOCK_TABLE_TYPES_CHECKED_CONTEXT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL_MEM];REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionFields S cval(source_flattenEnv out)` ASSUME_TAC THENL
   [MP_TAC(SPECL[
      `source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q))`;
      `S:st_ops`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
      `iws:(kname->num)->num->num`;`source_core mode`;`base:source_full_env`;`p:source_block_shape`;
      `isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
      `cval:kname->(kname->num)->V`;`fe:source_full_env`;`out:source_full_env`]
      SOURCE_PASS_BLOCK_TABLE_FIELDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL_MEM];REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[
    `source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q))`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`source_passShape q`;`fe:source_full_env`;
    `out:source_full_env`;`blocks:source_lfp_datum list`]SOURCE_BLOCK_TABLES_HISTORY_INSTALLED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_NAMES];
      ASM_MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_SCOPE]];
    REWRITE_TAC[]]);;
let source_projection_available_block_history_checked_context_theorems=["SOURCE_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY_CHECKED_CONTEXT",SOURCE_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY_CHECKED_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION ACCEPTED BLOCK HISTORY VERIFIED] %s\n%!" name)source_projection_available_block_history_checked_context_theorems;;
