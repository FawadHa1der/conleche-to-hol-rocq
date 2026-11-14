(* Successful actual former and constructor passes establish all new eta
   references and preserve older references, without semantic assumptions. *)
open Con_leche;;
open Source_eta_names_install;;
open Source_ctor_native_install;;
let SOURCE_ACCEPTED_CTORS_ETA_NAMES = prove
 (`!r env p isRec out cvs p1 cr css sorts final.
   source_etaNames env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   final=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out ==>
   source_etaNames final final`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh out(MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth env final` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `out:kenv` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH];ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CTORS_LOOKUP_GROWTH]];ALL_TAC] THEN
  SUBGOAL_THEN `source_etaNames final env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ETA_NAMES_GROW];ALL_TAC] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env /\ source_allCtors p1=source_allCtors p /\
    LENGTH(cvs:constant_val list)=LENGTH(source_bs_members p1)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS];
      ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP]];ALL_TAC] THEN
  SUBGOAL_THEN `source_etaNames final out` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `out=source_consBlockInds p1 isRec cvs 0 env`] THEN
    MATCH_MP_TAC SOURCE_FORMERS_ETA_NAMES THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    MAP_EVERY X_GEN_TAC[`j:num`;`cv:constant_val`] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`p1:source_block_shape`;`out:kenv`;`j:num`;`isRec:bool`]SOURCE_BLOCK_ETA_TARGET_PRESENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `final=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out`] THEN
  MATCH_MP_TAC SOURCE_SUM_CTORS_ETA_NAMES THEN ASM_MESON_TAC[]);;
let source_eta_names_accepted_theorems=["SOURCE_ACCEPTED_CTORS_ETA_NAMES",SOURCE_ACCEPTED_CTORS_ETA_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA NAMES ACCEPTED VERIFIED] %s\n%!" name)source_eta_names_accepted_theorems;;
