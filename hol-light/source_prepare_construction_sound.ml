(* Complete source major preparation composes actual conversion,
   weak-head normalization and literal handling for all stored rule flags. *)
open Con_leche;;
open Source_major_sound;;
open Source_major_construction_sound;;
open Source_major_eta_guards;;
open Source_semantic_services;;
let SOURCE_PREPARE_CONSTRUCTION_SOUND = prove
 (`!S cval env phi coreMode mode limit fuel d recName rules major out.
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   source_etaBuildValues S cval env /\ ALL(source_ruleEtaGuard env)rules /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_prepareMajor mode(source_pureKnot coreMode fuel)env d recName rules major=INR out ==>
   source_redClaim S cval env phi d major out`,
  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_PREPARE_MAJOR_SOUND THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_pureKnot coreMode fuel`;`recName:kname`;`rules:rec_rule list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`a:kexpr`;`b:kexpr`] THEN DISCH_TAC THEN
  MP_TAC(spec SOURCE_MAJOR_CONSTRUCTION_SOUND [`a:kexpr`,`major:kexpr`;`b:kexpr`,`out:kexpr`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let SOURCE_ACCEPTED_PREPARE_CONSTRUCTION = prove
 (`!S cval env phi coreMode mode limit fuel ds calls pins fe recName cv mi rp rules d major out.
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   source_etaBuildValues S cval env /\
   source_checkFullFold calls pins source_fullEmpty ds=INR fe /\ env=source_flattenEnv fe /\
   Env_find env recName=SOME(CIRec cv mi rp rules) /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_prepareMajor mode(source_pureKnot coreMode fuel)env d recName rules major=INR out ==>
   source_redClaim S cval env phi d major out`,
  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_ruleEtaGuard env)rules` ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[GSYM(ASSUME `env=source_flattenEnv fe`)]
      (MATCH_MP(SPECL[`ds:kdeclaration list`;`calls:source_calls`;`pins:nat_pin_set list`;
         `fe:source_full_env`;`recName:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`]
        SOURCE_ACCEPTED_REC_ETA_GUARDS)
       (CONJ(ASSUME `source_checkFullFold calls pins source_fullEmpty ds=INR fe`)
        (REWRITE_RULE[ASSUME `env=source_flattenEnv fe`]
          (ASSUME `Env_find env recName=SOME(CIRec cv mi rp rules)`)))));ALL_TAC] THEN
  MP_TAC(spec SOURCE_PREPARE_CONSTRUCTION_SOUND []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_prepare_construction_sound_theorems=[
 "SOURCE_PREPARE_CONSTRUCTION_SOUND",SOURCE_PREPARE_CONSTRUCTION_SOUND;
 "SOURCE_ACCEPTED_PREPARE_CONSTRUCTION",SOURCE_ACCEPTED_PREPARE_CONSTRUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREPARE CONSTRUCTION SOUND VERIFIED] %s\n%!" name)source_prepare_construction_sound_theorems;;
