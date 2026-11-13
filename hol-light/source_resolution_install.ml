(* Accepted ordinary stages and temporary former installation retain the
   raw support checked by the source guards, including normalized signatures. *)
open Con_leche;;
open Source_resolution_stored;;
let SOURCE_INFO_FORMER_RESOLVED = prove
 (`!support cv caps. source_infoResolved support(CIIndAll cv caps) <=> source_constsResolve support(cv_type cv)`,
  REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal;const_value;distinctness "option";distinctness "constant_info"]);;
let SOURCE_FORMERS_STORED_RESOLVED = prove
 (`!cvs support env p isRec i. source_storedResolved support env /\ ALL(\cv. source_constsResolve support(cv_type cv))cvs ==>
   source_storedResolved support(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_STORED_RESOLVED_CONS THEN ASM_REWRITE_TAC[SOURCE_INFO_FORMER_RESOLVED]);;
let SOURCE_ACCEPTED_FORMER_TYPES_RESOLVED = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   ALL(\cv. source_constsResolve env(cv_type cv))cvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `cv:constant_val` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
   `p1:source_block_shape`;`cv:constant_val`]SOURCE_BLOCK_MEMBER_SORT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[SOURCE_BLOCK_FORMER_CHECKED;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED = prove
 (`!r env p isRec out cvs p1. source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_storedResolved env out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\cv. source_constsResolve env(cv_type cv))cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_TYPES_RESOLVED];ALL_TAC] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ASM_MESON_TAC[SOURCE_FORMERS_STORED_RESOLVED]]);;
let SOURCE_ACCEPTED_FORMERS_RESOLUTION_SERVICES = prove
 (`!r env p isRec out cvs p1. source_storedResolved env env /\ source_resolutionProjections env env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_resolutionTypes env out /\ source_resolutionValues env out /\ source_resolutionRules env out /\
   source_resolutionProjections env out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedResolved env out` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED];ALL_TAC] THEN
  SUBGOAL_THEN `env_tables out=env_tables env` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_INDS_TABLES];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_RESOLVED_SERVICES];
    ASM_MESON_TAC[SOURCE_STORED_RESOLVED_SERVICES];
    ASM_MESON_TAC[SOURCE_STORED_RESOLVED_SERVICES];
    UNDISCH_TAC `source_resolutionProjections env env` THEN REWRITE_TAC[SOURCE_RESOLUTION_PROJECTIONS;ENV_FINDPROJ] THEN
    ASM_REWRITE_TAC[]]);;
let SOURCE_DEFINITION_STORED_RESOLVED = prove
 (`!r env cv value hint out. source_storedResolved env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkDefnVal r env cv value hint=INR out ==> source_storedResolved out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_STORED_RESOLVED_EXTEND THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_CHECKED_DEFINITION_RESOLVED]);;
let SOURCE_OPAQUE_STORED_RESOLVED = prove
 (`!r env cv value out. source_storedResolved env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkOpaqueVal r env cv value=INR out ==> source_storedResolved out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_STORED_RESOLVED_EXTEND THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_CHECKED_AXIOM_RESOLVED]);;
let SOURCE_THEOREM_STORED_RESOLVED = prove
 (`!r env cv value out. source_storedResolved env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkThmVal r env cv value=INR out ==> source_storedResolved out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_STORED_RESOLVED_EXTEND THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_CHECKED_THEOREM_RESOLVED]);;
let source_resolution_install_theorems=[
 "SOURCE_INFO_FORMER_RESOLVED",SOURCE_INFO_FORMER_RESOLVED;
 "SOURCE_FORMERS_STORED_RESOLVED",SOURCE_FORMERS_STORED_RESOLVED;
 "SOURCE_ACCEPTED_FORMER_TYPES_RESOLVED",SOURCE_ACCEPTED_FORMER_TYPES_RESOLVED;
 "SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED",SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED;
 "SOURCE_ACCEPTED_FORMERS_RESOLUTION_SERVICES",SOURCE_ACCEPTED_FORMERS_RESOLUTION_SERVICES;
 "SOURCE_DEFINITION_STORED_RESOLVED",SOURCE_DEFINITION_STORED_RESOLVED;
 "SOURCE_OPAQUE_STORED_RESOLVED",SOURCE_OPAQUE_STORED_RESOLVED;
 "SOURCE_THEOREM_STORED_RESOLVED",SOURCE_THEOREM_STORED_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION INSTALL VERIFIED] %s\n%!" name)source_resolution_install_theorems;;
