(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_complete_ctor_state;;
open Source_anyfuel_prefix;;
open Source_block_pass_positivity;;
open Source_block_pass_uniform_witnesses;;
open Source_container_history_accepted_recursive_installed_state;;
open Source_container_history_complete_block_pass_state;;
open Source_container_history_complete_ctor_state;;
open Source_container_history_installed_state;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_eta_names_block;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_COMPLETE_BLOCK_PASS_STATE = prove
 (`!S cval ds pins base p mode anyFuel q blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)cval blocks /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockPass(source_pureKnot mode anyFuel)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) ==>
   ?ctx hs outs st.
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestUniform ctx(source_passCtors q)=INR T /\
    source_nestRoot(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs /\
    source_containerHistoryInstalledState S
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_containerHistoryInstalledState S(source_flattenEnv base)cval blocks`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_UNIFORM_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(source_blockRawRec p <=> source_blockRawRec(source_passShape q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`source_blockRawRec p`;
     `env:kenv`;`source_passFormers q`;`source_passShape q`]SOURCE_ACCEPTED_RAW_REC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`source_blockRawRec p`;`env:kenv`;`source_passFormers q`;`source_passShape q`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `source_passCtors q`;`source_passSorts q`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`blocks:source_lfp_datum list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_COMPLETE_CONSTRUCTORS) THEN ASM_REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE]);;
let source_anyfuel_container_history_complete_block_pass_state_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_COMPLETE_BLOCK_PASS_STATE",SOURCE_ANYFUEL_CONTAINER_HISTORY_COMPLETE_BLOCK_PASS_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_complete_block_pass_state_theorems;;
