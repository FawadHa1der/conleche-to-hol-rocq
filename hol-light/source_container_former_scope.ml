(* Actual temporary former installation preserves the three source lookup
   cases: current group, stored datum, or native zero-parameter group. *)
open Con_leche;;
open Source_former_results;;
open Source_block_telescope;;

open Source_positivity_expansion_scope;;
open Source_positivity_stage_scope;;
open Source_container_former_retention;;
open Source_former_positions;;
open Source_former_lookup;;
open Source_block_formers;;
open Source_block_metadata;;
open Source_stored_lfp_data;;
open Source_list_inst;;
let SOURCE_ACCEPTED_FORMERS_EXPANSION_SCOPE = prove
 (`!r prior p isRec env cvs p1 blocks.
   source_posExpansionScope prior blocks [] /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r prior p isRec=INR(env,cvs,p1) ==>
   source_posExpansionScope env blocks(source_memberNames p1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh prior cvs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_FRESH THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;`p1:source_block_shape`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `env=source_consBlockInds p1 isRec cvs 0 prior /\ MAP cv_name cvs=source_memberNames p1`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_EXPANSION_SCOPE] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `MEM(n:kname)(source_memberNames p1)` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FORMERS_LOOKUP_CAPS_ALL THEN
    MAP_EVERY EXISTS_TAC[`cvs:constant_val list`;`isRec:bool`;`0`;`prior:kenv`;`n:kname`;`cv:constant_val`] THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN SUBGOAL_THEN `Env_find prior n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER];ALL_TAC] THEN
    MP_TAC(SPECL[`n:kname`;`cv:constant_val`;`caps:ind_caps`]
      (REWRITE_RULE[SOURCE_POS_EXPANSION_SCOPE](ASSUME `source_posExpansionScope prior blocks []`))) THEN
    ASM_REWRITE_TAC[MEM] THEN DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
      (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `nativeCtors:(constant_val#num)list` ASSUME_TAC))) THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `nativeCtors:(constant_val#num)list` THEN
    MP_TAC(SPECL[`cvs:constant_val list`;`prior:kenv`;`p1:source_block_shape`;`isRec:bool`;`0`;
      `n:kname`;`cv:constant_val`;`caps:ind_caps`]SOURCE_FORMERS_TARGET_CONTAINER_RETAINED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(fun th ->
      REWRITE_TAC[ASSUME `env=source_consBlockInds p1 isRec cvs 0 prior`;th] THEN
      ACCEPT_TAC(ASSUME `source_targetCtorsOf prior n=SOME(0,nativeCtors)`))]]);;
let SOURCE_EXPANSION_SCOPE_CURRENT_APPENDED = prove
 (`!env blocks roots D. source_posExpansionScope env blocks roots /\ source_lfpNames D=roots ==>
   source_posExpansionScope env(APPEND blocks[D])[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_POS_EXPANSION_ROOTS_COVERED THEN EXISTS_TAC `roots:kname list` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_EXPANSION_SCOPE_APPEND THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:kname` THEN DISCH_TAC THEN EXISTS_TAC `D:source_lfp_datum` THEN
    REWRITE_TAC[MEM_APPEND;MEM] THEN
    SUBGOAL_THEN `?m. m<LENGTH(roots:kname list) /\ EL m roots=n`
      (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[MEM_EXISTS_EL];EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN]]]);;
let source_container_former_scope_theorems=[
 "SOURCE_ACCEPTED_FORMERS_EXPANSION_SCOPE",SOURCE_ACCEPTED_FORMERS_EXPANSION_SCOPE;
 "SOURCE_EXPANSION_SCOPE_CURRENT_APPENDED",SOURCE_EXPANSION_SCOPE_CURRENT_APPENDED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER FORMER SCOPE VERIFIED] %s\n%!" name)source_container_former_scope_theorems;;
