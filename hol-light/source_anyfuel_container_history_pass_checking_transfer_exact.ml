(* Source-only arbitrary-fuel recursor/table connection. All original
   statements are preserved. The exact recorded values/environments are
   substituted literally, avoiding abbreviation-orientation assumptions.
   Actual local assumptions are selected from the tactic context. No new
   callback/common-fuel premise; uncompiled/unsealed. *)
(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_context_exact;;
open Source_anyfuel_container_history_recursive_ctor_model;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_block_pass_positivity;;
open Source_container_history_accepted_stored_lfp;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_static_state;;
open Source_eta_names_block;;
open Source_recorded_lfp_signature;;

let SOURCE_ANYFUEL_CONTAINER_PASS_CHECKING_TRANSFER_EXACT = prove
 (`!S priorval ds pins base p mode anyFuel q blocks ctx hs outs st.
   let normalEnv=source_flattenEnv(source_passEnv q) in
   let normalval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
     source_positiveIndexLevels(source_passShape q)outs(source_passFormers q) in
   let genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv in
   let next=source_recordedCtorReadings S priorval(source_flattenEnv base)normalval normalEnv
     ctx source_positiveIndexLevels(source_passShape q)outs in
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks /\
   source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockPass(source_pureKnot mode anyFuel)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find normalEnv)=INR(ctx,hs) /\
   source_nestUniform ctx(source_passCtors q)=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)normalEnv ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)normalEnv ctx(source_passCtors q)outs=INR T ==>
   source_containerAvailableHistoryState S normalval normalEnv /\
   GradedTransfer S normalval normalEnv next genEnv`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (source_context_tactic(fun local -> STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_STATIC_STATE]
    (local `source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks`)))) THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;
    `source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `before:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(source_blockRawRec p <=> source_blockRawRec(source_passShape q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
      `source_blockRawRec p`;`before:kenv`;`source_passFormers q`;`source_passShape q`]
      SOURCE_ACCEPTED_RAW_REC) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!phi. source_callsSound S priorval(source_flattenEnv base)phi(source_pureKnot mode anyFuel)`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?first. source_nthOption(source_passFormers q)0=SOME first`
    (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`ds:kdeclaration list`;
      `source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`base:source_full_env`;`p:source_block_shape`;
      `source_blockRawRec p`;`source_flattenEnv(source_passEnv q)`;`source_passFormers q`;
      `source_passShape q`;`ctx:source_nest_ctx`;`hs:kexpr list`;`source_pureKnot mode anyFuel`;
      `source_passCtors q`;`source_passSorts q`;`mode:source_mode`;`anyFuel:num`;
      `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;`source_positiveIndexLevels`]
      SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[]];
    MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`ds:kdeclaration list`;
      `pins:nat_pin_set list`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;
      `source_flattenEnv(source_passEnv q)`;`source_passFormers q`;`source_passShape q`;
      `ctx:source_nest_ctx`;`hs:kexpr list`;`source_passCtors q`;`source_passSorts q`;
      `mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
      `source_positiveIndexLevels`;`first:constant_val`;`blocks:source_lfp_datum list`]
      SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_MODEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]]]);;
let source_anyfuel_container_history_pass_checking_transfer_exact_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_PASS_CHECKING_TRANSFER_EXACT",SOURCE_ANYFUEL_CONTAINER_PASS_CHECKING_TRANSFER_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_pass_checking_transfer_exact_theorems;;
