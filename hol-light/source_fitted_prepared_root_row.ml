(* Select the actual constructor row in the accepted ALL2 forest. Both
   the current-member position and its ordinary positivity derivation
   come from source execution; no selected-forest callback is supplied. *)
open Con_leche;;
open Source_fitted_candidate_root_row;;
open Source_major_ctor_source;;
open Source_constructor_indices;;
open Source_positivity_instantiated_derivation;;
open Source_block_telescope;;
open Source_hole_assignments;;
open Source_member_holes;;
open Source_stored_lfp_data;;
open Source_nest_records;;
let SOURCE_FITTED_ROOT_CANDIDATE_AGREEMENT = prove
 (`!S current ctx rootPhi initial X Y.
   source_lfpNames current=source_ctxNames ctx ==>
   source_agreeOff(source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))
    (source_lfpFrame S current rootPhi initial X)(source_lfpFrame S current rootPhi initial Y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx 0=source_ctxNumParams ctx+source_lfpMembers current` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;SOURCE_LFP_MEMBERS;ADD_CLAUSES;
     ASSUME `source_lfpNames current=source_ctxNames ctx`];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FRAME] THEN MATCH_MP_TAC SOURCE_PUSHED_HOLES_AGREE THEN
  REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH]);;
let SOURCE_FITTED_PREPARED_ROOT_ROW = prove
 (`!r fe inputShape isRec pass genEnv tys generated ctx holes forests current major m j cv nf.
   source_checkBlockPass r fe inputShape isRec=INR pass /\
   source_classesNfs r genEnv(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR generated /\
   MEM major generated /\ source_lfpTableShape current /\
   source_lfpNames current=source_memberNames(source_passShape pass) /\
   source_nthOption(source_lfpNames current)m=SOME(source_majorInd major) /\
   source_nthOption(source_majorCtors major)j=SOME(cv,nf) /\
   ALL2(\cs ts. source_posInstDeriv r(source_flattenEnv(source_passEnv pass))ctx
    (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)
     (source_ctxNames ctx)holes cs)ts)(source_passCtors pass)forests ==>
   source_majorMember major=SOME m /\
   m<LENGTH(source_memberNames(source_passShape pass)) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt(source_passShape pass)m))j=SOME(cv,nf) /\
   ?rowRoots.
    MEM rowRoots forests /\ MEM(source_majorCtors major)(source_passCtors pass) /\
    MEM(cv,nf)(source_majorCtors major) /\
    source_posDeriv r(source_flattenEnv(source_passEnv pass))ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)
      (source_ctxNames ctx)holes(source_majorCtors major))rowRoots`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_majorCtorSource(source_flattenEnv(source_passEnv pass))
   (source_passShape pass)(source_passCtors pass)major` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`inputShape:source_block_shape`;`isRec:bool`;
     `pass:source_block_pass`;`genEnv:kenv`;`tys:kexpr list`;`generated:source_target_major list`]
      SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(MP_TAC o SPEC `major:source_target_major` o REWRITE_RULE[GSYM ALL_MEM])] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`current:source_lfp_datum`;`r:source_calls`;`fe:source_full_env`;
   `inputShape:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;`major:source_target_major`;`m:num`]
   SOURCE_FITTED_CURRENT_MAJOR_ROW) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS th))] THEN
  SUBGOAL_THEN `source_nthOption(source_passCtors pass)m=SOME(source_majorCtors major)` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_MAJOR_CTOR_SOURCE;ASSUME `source_majorMember major=SOME m`]
     (ASSUME `source_majorCtorSource(source_flattenEnv(source_passEnv pass))
      (source_passShape pass)(source_passCtors pass)major`)) THEN
    SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_RUN]
   (ASSUME `source_nthOption(source_passCtors pass)m=SOME(source_majorCtors major)`)) THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`source_passCtors pass`;`forests:(source_pos_tree list)list`;
   `\cs ts. source_posInstDeriv r(source_flattenEnv(source_passEnv pass))ctx
    (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)
     (source_ctxNames ctx)holes cs)ts`;`m:num`]SOURCE_ALL2_AT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[BETA_THM;ASSUME `EL m(source_passCtors pass)=source_majorCtors major`] THEN STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_RUN;
     ASSUME `source_lfpNames current=source_memberNames(source_passShape pass)`]
     (ASSUME `source_nthOption(source_lfpNames current)m=SOME(source_majorInd major)`)) THEN SIMP_TAC[];
    REWRITE_TAC[GSYM(ASSUME `source_majorCtors major=source_ms_ctors(source_blockMemberAt(source_passShape pass)m)`)] THEN
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `EL m(forests:(source_pos_tree list)list)` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEM_EL THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM(ASSUME `EL m(source_passCtors pass)=source_majorCtors major`)] THEN
      MATCH_MP_TAC MEM_EL THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_RUN](ASSUME `source_nthOption(source_majorCtors major)j=SOME(cv,nf)`)) THEN
      MESON_TAC[MEM_EL];
      MATCH_MP_TAC SOURCE_POS_INST_DERIV_FORGET THEN FIRST_ASSUM ACCEPT_TAC]]);;
let source_fitted_prepared_root_row_theorems=[
 "SOURCE_FITTED_ROOT_CANDIDATE_AGREEMENT",SOURCE_FITTED_ROOT_CANDIDATE_AGREEMENT;
 "SOURCE_FITTED_PREPARED_ROOT_ROW",SOURCE_FITTED_PREPARED_ROOT_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED PREPARED ROOT ROW VERIFIED] %s\n%!" name)source_fitted_prepared_root_row_theorems;;
