(* Source-only arbitrary-fuel accepted table fold. The original fixed-fuel
   and anyfuel sources are preserved. The induction carries native records,
   checking-to-current graded transfer, retained constructor readings, and
   both projection laws; it assumes full installed history only at the
   actual input. Every anyfuel specialization includes the current fuel.
   Uncompiled/unsealed; no common-fuel or semantic callback premise added. *)
(* Source-only same-statement accepted-block history consumer of the
   literal-table invariant. Full installed history is needed only at the
   actual pretable input; new projection laws are both derived by the fold. *)
(* Source-only joint table invariant consumer. Full installed history is
   assumed only at the input; both output projection laws come from the same
   concrete table-fold induction. The original theorem statement is exact. *)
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
open Source_anyfuel_prefix;;
open Source_context_exact;;
open Source_projection_installed_datum_exact;;
open Source_anyfuel_projection_available_table_invariant_direct;;
open Source_projection_table_history;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_structure_invariant;;
open Source_resolution_reading;;
open Source_nat_growth;;
open Source_declaration_checks;;
open Source_anyfuel_full_table_names;;
open Source_anyfuel_full_scope;;
let SOURCE_ANYFUEL_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY_DIRECT = prove
 (`!S D priorval normalval checkval cval mode anyFuel pins ds base p isRec q ctx hs iws outs st blocks fe out.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\ MEM D blocks /\
   source_containerAvailableHistoryState S checkval(source_flattenEnv(source_passEnv q)) /\ source_verifiedChecks mode /\
   GradedTransfer S checkval(source_flattenEnv(source_passEnv q))cval(source_flattenEnv fe) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)base p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   source_nestRoot(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   D=source_recordedLfpData S priorval(source_flattenEnv base)ctx iws(source_passShape q)outs /\
   source_retainedNames
    (source_recordedCtorReadings S priorval(source_flattenEnv base)normalval
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))cval(source_flattenEnv fe) /\
   source_checkBlockTables(source_passShape q)
    (source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q)))fe=INR out /\
   source_anyFuelPrefix ds pins out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)cval blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv fe`;`cval:kname->(kname->num)->V`;
    `blocks:source_lfp_datum list`;`D:source_lfp_datum`]SOURCE_INSTALLED_PROJECTION_DATUM_EXACT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `source_projectionTypes S cval(source_flattenEnv fe) /\
    source_projectionFields S cval(source_flattenEnv fe)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_CONTAINER_HISTORY_STATE;SOURCE_STRUCTURE_LAWS];ALL_TAC] THEN
  MP_TAC(SPECL[
    `source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q))`;
    `S:st_ops`;`D:source_lfp_datum`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
    `base:source_full_env`;`checkval:kname->(kname->num)->V`;`cval:kname->(kname->num)->V`;`mode:source_mode`;`anyFuel:num`;
    `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
    `fe:source_full_env`;`out:source_full_env`]SOURCE_ANYFUEL_AVAILABLE_PASS_BLOCK_TABLE_INVARIANT_DIRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL_MEM];STRIP_TAC] THEN
  MP_TAC(SPECL[
    `source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q))`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`source_passShape q`;`fe:source_full_env`;
    `out:source_full_env`;`blocks:source_lfp_datum list`]SOURCE_BLOCK_TABLES_HISTORY_INSTALLED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_NAMES];
      ASM_MESON_TAC[SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_SCOPE]];
    REWRITE_TAC[]]);;
let source_anyfuel_projection_available_block_history_direct_theorems=["SOURCE_ANYFUEL_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY_DIRECT",SOURCE_ANYFUEL_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY_DIRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION ACCEPTED BLOCK HISTORY VERIFIED] %s\n%!" name)source_anyfuel_projection_available_block_history_direct_theorems;;
