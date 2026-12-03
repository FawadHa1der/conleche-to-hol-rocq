(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_full_scope;;
open Source_anyfuel_full_table_names;;
open Source_anyfuel_prefix;;
open Source_anyfuel_projection_available_block_table_types;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_declaration_checks;;
open Source_nat_growth;;
open Source_projection_installed_datum;;
open Source_projection_pass_table_fields;;
open Source_projection_table_history;;
open Source_resolution_reading;;
open Source_structure_invariant;;

let SOURCE_ANYFUEL_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY = prove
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
    `blocks:source_lfp_datum list`;`D:source_lfp_datum`]SOURCE_INSTALLED_PROJECTION_DATUM) THEN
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
      `checkval:kname->(kname->num)->V`;`cval:kname->(kname->num)->V`;`mode:source_mode`;`anyFuel:num`;
      `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;
      `fe:source_full_env`;`out:source_full_env`]SOURCE_ANYFUEL_AVAILABLE_PASS_BLOCK_TABLE_TYPES_NATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL_MEM];REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionFields S cval(source_flattenEnv out)` ASSUME_TAC THENL
   [MP_TAC(SPECL[
      `source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q))`;
      `S:st_ops`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
      `iws:(kname->num)->num->num`;`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;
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
     [ASM_MESON_TAC[SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_NAMES];
      ASM_MESON_TAC[SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_SCOPE]];
    REWRITE_TAC[]]);;
let source_anyfuel_projection_available_block_history_theorems=[
 "SOURCE_ANYFUEL_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY",SOURCE_ANYFUEL_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_projection_available_block_history_theorems;;
