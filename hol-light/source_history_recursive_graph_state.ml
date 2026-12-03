(* The actual block pass constructs every persistent semantic companion
   used by the generated graph, including exact constructor computation
   and lossless index packing. Source sorts and Prop erasure are unchanged. *)
open Con_leche;;
open Source_block_pass_positivity;;
open Source_eta_names_block;;
open Source_history_state;;
open Source_available_history_state;;
open Source_history_accepted_recursive_installed_state;;
open Source_history_recursive_block_pass_state;;
open Source_history_accepted_ctor_value_coverage;;
open Source_stored_positive_indices;;
open Source_stored_injection_law;;
let SOURCE_HISTORY_RECURSIVE_BLOCK_GRAPH_STATE = prove
 (`!S cval ds pins base p mode q blocks.
   source_lfpCtorValueCoverage S cval(source_flattenEnv base)blocks /\
   source_lfpPositiveIndexCoverage blocks /\ source_lfpInjectionCoverage S blocks /\
   SetTheory S /\ source_historyLfpInstalledState S(source_flattenEnv base)cval blocks /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockPass(source_core mode)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) ==>
   ?ctx hs outs st.
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestUniform ctx(source_passCtors q)=INR T /\
    source_nestRoot(source_core mode)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll(source_core mode)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs /\
    source_historyLfpInstalledState S
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpCtorValueCoverage S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpPositiveIndexCoverage(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\ source_lfpInjectionCoverage S(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST[`source_positiveIndexLevels`,`iws:(kname->num)->num->num`](SPEC_ALL SOURCE_HISTORY_RECURSIVE_BLOCK_PASS_STATE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`source_core mode`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `out:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(source_blockRawRec p <=> source_blockRawRec(source_passShape q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;`source_blockRawRec p`;
      `out:kenv`;`source_passFormers q`;`source_passShape q`]SOURCE_ACCEPTED_RAW_REC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`source_blockRawRec p`;`source_flattenEnv(source_passEnv q)`;`source_passFormers q`;`source_passShape q`;
     `ctx:source_nest_ctx`;`hs:kexpr list`;`source_passCtors q`;`source_passSorts q`;`mode:source_mode`;
     `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;`source_positiveIndexLevels`;
     `blocks:source_lfp_datum list`]SOURCE_HISTORY_ACCEPTED_LFP_CTOR_VALUE_COVERAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_HISTORY_LFP_INSTALLED_STATE];ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SOURCE_POSITIVE_INDEX_COVERAGE_APPEND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_INJECTION_COVERAGE_APPEND THEN ASM_REWRITE_TAC[]]);;
let source_history_recursive_graph_state_theorems=["SOURCE_HISTORY_RECURSIVE_BLOCK_GRAPH_STATE",SOURCE_HISTORY_RECURSIVE_BLOCK_GRAPH_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE GRAPH STATE VERIFIED] %s\n%!" name)source_history_recursive_graph_state_theorems;;
