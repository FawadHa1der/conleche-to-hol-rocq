(* The actual typed eta branch is sound from the construction invariant
   and the smaller-fuel callback claims, including unchanged fallbacks. *)
open Con_leche;;
open Source_claims;;
open Source_major_eta_execution;;
open Source_eta_build_fabrication_red;;
let SOURCE_MAJOR_ETA_BUILD_SOUND = prove
 (`!S cval env phi callerMode coreMode fuel d rl cvj cnP tn former caps major out.
   SetTheory S /\ source_etaBuildFamily S cval env tn former caps /\ caps_eta caps /\
   source_callsSound S cval env phi(source_pureKnot coreMode fuel) /\
   source_majorTyped callerMode(source_pureKnot coreMode fuel)env d SourceMajorEta rl cvj cnP tn former caps major=INR out ==>
   source_redClaim S cval env phi d major out`,
  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`callerMode:source_mode`;`source_pureKnot coreMode fuel`;`env:kenv`;`d:num`;
    `rl:rec_rule`;`cvj:constant_val`;`cnP:num`;`tn:kname`;`former:constant_val`;
    `caps:ind_caps`;`major:kexpr`;`out:kexpr`]SOURCE_MAJOR_ETA_TYPED_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `tm:kexpr`(X_CHOOSE_THEN `us:klevel list` STRIP_ASSUME_TAC)))) THENL
   [ASM_REWRITE_TAC[SOURCE_RED_REFL];ALL_TAC] THEN
  MP_TAC(spec SOURCE_ETA_BUILD_FAB_RED []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]]);;
let source_major_eta_build_sound_theorems=["SOURCE_MAJOR_ETA_BUILD_SOUND",SOURCE_MAJOR_ETA_BUILD_SOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR ETA BUILD SOUND VERIFIED] %s\n%!" name)source_major_eta_build_sound_theorems;;
