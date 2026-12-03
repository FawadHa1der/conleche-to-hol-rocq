(* New eta formers are inert until their checked fresh constructor exists;
   previously available families retain both exact semantic heads. *)
open Con_leche;;
open Source_former_lookup;;
open Source_eta_available_values;;
open Source_eta_build_family;;
open Source_former_eta_install;;
let SOURCE_FORMERS_ETA_AVAILABLE = prove
 (`!cvs p isRec i env S w cval.
   source_etaAvailableValues S cval env /\ source_nameNodup(MAP cv_name cvs) /\
   (!j cv. source_nthOption cvs j=SOME cv /\ caps_eta(source_blockCapsAt p(i+j)isRec) ==>
      Env_find(source_consBlockInds p isRec cvs i env)(caps_etaCtor(source_blockCapsAt p(i+j)isRec))=NONE) ==>
   source_etaAvailableValues S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_AVAILABLE_VALUES] THEN
  MAP_EVERY X_GEN_TAC[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`ctor:constant_val`;`np:num`;`nf:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `caps_eta caps` THENL [ALL_TAC;ASM_REWRITE_TAC[SOURCE_ETA_BUILD_FAMILY]] THEN
  SUBGOAL_THEN `~MEM(tn:kname)(MAP cv_name cvs) /\ Env_find env tn=SOME(CIIndAll former caps)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FORMERS_ETA_OLD THEN MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`isRec:bool`;`i:num`;`caps_etaCtor caps`;`ctor:constant_val`;`np:num`;`nf:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~MEM(caps_etaCtor caps)(MAP cv_name cvs) /\ Env_find env(caps_etaCtor caps)=SOME(CICtor ctor np nf)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FORMERS_CTOR_OLD THEN MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`isRec:bool`;`i:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`ctor:constant_val`;`np:num`;`nf:num`]
    (REWRITE_RULE[SOURCE_ETA_AVAILABLE_VALUES](ASSUME `source_etaAvailableValues S cval env`))) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ETA_BUILD_FAMILY] THEN
  ASM_SIMP_TAC[SOURCE_FORMERS_LOOKUP_OTHER;SOURCE_FORMERS_HEAD_OLD]);;
let source_former_eta_available_theorems=["SOURCE_FORMERS_ETA_AVAILABLE",SOURCE_FORMERS_ETA_AVAILABLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FORMER ETA AVAILABLE VERIFIED] %s\n%!" name)source_former_eta_available_theorems;;
