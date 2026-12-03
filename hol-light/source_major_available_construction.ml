(* All actual major-conversion branches preserve the major, using
   checked K/And fabrication and constructed eta values at stored heads. *)
open Con_leche;;
open Source_claims;;
open Source_eta_build_family;;
open Source_eta_available_values;;
open Source_major_eta_guards;;
open Source_major_noneta_typed_sound;;
open Source_major_eta_build_sound;;
open Source_major_conversion_execution;;
let SOURCE_MAJOR_AVAILABLE_CONSTRUCTION_SOUND = prove
 (`!S cval env phi coreMode mode limit fuel d recName rules major out.
   SetTheory S /\ source_verifiedChecks mode /\ source_etaAvailableValues S cval env /\
   ALL(source_ruleEtaGuard env)rules /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_majorToCtor mode(source_pureKnot coreMode fuel)env d recName rules major=INR out ==>
   source_redClaim S cval env phi d major out`,
  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`source_pureKnot coreMode fuel`;`env:kenv`;`d:num`;`recName:kname`;
    `rules:rec_rule list`;`major:kexpr`;`out:kexpr`]SOURCE_MAJOR_CONVERSION_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `branch:source_major_branch`(X_CHOOSE_THEN `rl:rec_rule`(X_CHOOSE_THEN `cvj:constant_val`
    (X_CHOOSE_THEN `cnP:num`(X_CHOOSE_THEN `cnF:num`(X_CHOOSE_THEN `tn:kname`(X_CHOOSE_THEN `tus:klevel list`
    (X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)))))))))) THENL
   [ASM_REWRITE_TAC[SOURCE_RED_REFL];ALL_TAC] THEN
  ASM_CASES_TAC `branch=SourceMajorEta` THENL
   [ALL_TAC;
    MP_TAC(spec SOURCE_MAJOR_NONETA_TYPED_SOUND []) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]] THEN
  ASSUME_TAC(MATCH_MP(ASSUME `branch=SourceMajorEta ==> rr_eta rl`)(ASSUME `branch=SourceMajorEta`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `branch=SourceMajorEta`]) THEN
  SUBGOAL_THEN `source_ruleEtaGuard env rl` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_ruleEtaGuard env)rules` THEN ASM_REWRITE_TAC[ALL];ALL_TAC] THEN
  SUBGOAL_THEN `caps_eta caps /\ caps_etaCtor caps=rr_ctor rl /\ cv_lparams cvj=cv_lparams former` STRIP_ASSUME_TAC THENL
   [MP_TAC(spec SOURCE_RULE_ETA_CAPS []) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_etaBuildFamily S cval env tn former caps` ASSUME_TAC THENL
   [MP_TAC(SPECL[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`cvj:constant_val`;`cnP:num`;`cnF:num`]
      (REWRITE_RULE[SOURCE_ETA_AVAILABLE_VALUES](ASSUME `source_etaAvailableValues S cval env`))) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_callsSound S cval env phi(source_pureKnot coreMode fuel)` ASSUME_TAC THENL
   [ACCEPT_TAC(MATCH_MP(SPEC `fuel:num`(ASSUME
      `!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)`))(ASSUME `fuel<=limit`));ALL_TAC] THEN
  MP_TAC(spec SOURCE_MAJOR_ETA_BUILD_SOUND [`mode:source_mode`,`callerMode:source_mode`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_major_available_construction_theorems=["SOURCE_MAJOR_AVAILABLE_CONSTRUCTION_SOUND",SOURCE_MAJOR_AVAILABLE_CONSTRUCTION_SOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR AVAILABLE CONSTRUCTION VERIFIED] %s\n%!" name)source_major_available_construction_theorems;;
