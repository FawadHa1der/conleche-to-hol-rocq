(* The executed positivity derivation itself supplies supported node keys,
   including recursive constructor processing and cache-reset branches. *)
open Con_leche;;
open Source_positivity_resolution_inputs;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
open Source_resolution_syntax;;
open Source_resolution_crest;;
open Source_declaration_checks;;
open Source_nest_records;;
let SOURCE_POS_INST_DERIV_KEYS_RESOLVED = prove
 (`!r env ctx j ts. source_posInstDeriv r env ctx j ts ==>
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   source_posInputResolved env j ==> ALL(source_posKeyResolved env)(source_posForest ts)`,
  MATCH_MP_TAC SOURCE_POS_INST_DERIV_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_INPUT_RESOLVED;SOURCE_POS_FOREST_APPEND;SOURCE_POS_NODES;APPEND_NIL;ALL;ALL_APPEND;
   SOURCE_POS_KEY_RESOLVED;SOURCE_POS_KEY;SOURCE_KEYNAME;SOURCE_KEYARGS;SOURCE_CONSTS_RESOLVE;FST] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `source_constsResolve env(EForall a b)` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `source_constsResolve env(source_inst1(EFVar dep a)0 b)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ASM_MESON_TAC[]];
    MP_TAC(SPECL[`env:kenv`;`r:source_calls`;`dep:num`;`e:kexpr`;`w:kexpr`;`n:kname`;`us:klevel list`;`np:num`]
     SOURCE_POS_NORMALIZED_KEY_RESOLVED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`env:kenv`;`r:source_calls`;`dep:num`;`e:kexpr`;`w:kexpr`;`n:kname`;`us:klevel list`;`np:num`]
     SOURCE_POS_NORMALIZED_KEY_RESOLVED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
     `grp:(kname#kexpr)list`;`cs:(constant_val#num)list`]SOURCE_POS_FRAME_CTORS_RESOLVED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `source_constsResolve env crest` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_CREST_RESOLVES THEN MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;
       `ds:kexpr list`;`holes:kexpr list`;`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN
      ASM_REWRITE_TAC[SOURCE_RESOLVE_LEVELS;ALL_APPEND];ASM_MESON_TAC[]];
    SUBGOAL_THEN `source_constsResolve env(source_inst1(EFVar(base+j)a)0 b)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ASM_MESON_TAC[]]]);;
let source_positivity_derivation_resolution_theorems=["SOURCE_POS_INST_DERIV_KEYS_RESOLVED",SOURCE_POS_INST_DERIV_KEYS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY DERIVATION RESOLUTION VERIFIED] %s\n%!" name)source_positivity_derivation_resolution_theorems;;
