(* Verified K/And fabrication cannot alter a non-point major. The proof-point
   premise below is subsequently discharged by the hereditary fuel theorem. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_context;;
open Source_claims;;
open Source_io;;
open Source_prop_point;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_proof_irrel;;
open Source_prop_execution;;
open Source_major;;
open Source_literal_ops;;
let SOURCE_IO_PROP_POINT_AT = prove
 (`!S cval env phi d e ty Gamma rho. source_ioClaim S cval env phi d e ty /\ source_propPoint S cval env phi d ty /\
    source_frame d e /\ source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d e rho /\ GradedDenoted S cval env (source_readAt d e) phi rho ==>
    interp S cval env (source_readAt d e) phi rho = st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d ty /\ source_leavesSub ty e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma ty /\ source_leavesGr S cval env phi d ty rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORelN S cval env phi d e ty rho (interp S cval env (source_readAt d e) phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `source_propPoint S cval env phi d ty` THEN
  REWRITE_TAC[SOURCE_PROP_POINT] THEN ASM_MESON_TAC[SOURCE_OPEN_IORELN]);;
let SOURCE_POINT_RESCUE_RED = prove
 (`!S cval env phi d major ty fab. source_ioClaim S cval env phi d major ty /\
    source_propPoint S cval env phi d ty /\ source_scopeAllowed d fab major ==>
    source_redClaim S cval env phi d major fab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d fab /\ source_leavesSub fab major` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SCOPE_ALLOWED_FRAME]; ASM_REWRITE_TAC[]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[SOURCE_IO_PROP_POINT_AT]);;
let SOURCE_CHECKED_FABRICATION_SUCCESS = prove
 (`!mode r env d tmaj major fab out. source_verifiedChecks mode /\
    source_checkedFabrication mode r env d tmaj major fab = INR out ==>
    out = major \/ (out = fab /\ source_scopeAllowed d fab major /\ source_proofIrrel r env d fab major = INR T)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkedFabrication mode r env d tmaj major fab = INR out` THEN
  REWRITE_TAC[SOURCE_CHECKED_FABRICATION] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `tfab:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `eq:bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"] THENL [ALL_TAC; MESON_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `ok:bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_CHECKED_FABRICATION_FROM_POINT = prove
 (`!S cval r env phi mode d tmaj major fab out. source_verifiedChecks mode /\
    (!d e ty. source_call_inferio r env d e = INR ty ==> source_ioClaim S cval env phi d e ty) /\
    (!d ty tt u. source_call_inferio r env d ty = INR tt /\ source_call_whnf r env d tt = INR (ESort u) /\
      Level_eval phi u = 0 ==> source_propPoint S cval env phi d ty) /\
    source_checkedFabrication mode r env d tmaj major fab = INR out ==>
    source_redClaim S cval env phi d major out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `out = major \/ (out = fab /\ source_scopeAllowed d fab major /\ source_proofIrrel r env d fab major = INR T)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FABRICATION_SUCCESS]; ASM_REWRITE_TAC[SOURCE_RED_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `?ta tta u tb ttb v. source_call_inferio r env d fab = INR ta /\ source_call_inferio r env d ta = INR tta /\
      source_call_whnf r env d tta = INR (ESort u) /\ uc_equiv u LZero = SOME T /\
      source_call_inferio r env d major = INR tb /\ source_call_inferio r env d tb = INR ttb /\
      source_call_whnf r env d ttb = INR (ESort v) /\ uc_equiv v LZero = SOME T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROOF_IRREL_SUCCESS]; ALL_TAC] THEN
  SUBGOAL_THEN `Level_eval phi v = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[Level_compare.UC_EQUIV_SOUND; LEVEL_EVAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POINT_RESCUE_RED THEN EXISTS_TAC `tb:kexpr` THEN ASM_MESON_TAC[]);;
let SOURCE_CHECKED_FABRICATION_FUEL = prove
 (`!S cval r env phi limit fuel mode d tmaj major fab out. SetTheory S /\ source_hereditaryRecursion r env /\
    (!n d e t. n <= limit /\ source_call_inferio (r n) env d e = INR t ==> source_ioClaim S cval env phi d e t) /\
    (!n d e e'. n <= limit /\ source_call_whnf (r n) env d e = INR e' ==> source_redClaim S cval env phi d e e') /\
    fuel <= limit /\ source_verifiedChecks mode /\ source_checkedFabrication mode ((r:num->source_calls) fuel) env d tmaj major fab = INR out ==>
    source_redClaim S cval env phi d major out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (ISPECL
    [`S:st_ops`; `cval:kname->(kname->num)->V`; `(r:num->source_calls) fuel`; `env:kenv`; `phi:kname->num`;
     `mode:source_mode`; `d:num`; `tmaj:kexpr`; `major:kexpr`; `fab:kexpr`; `out:kexpr`] SOURCE_CHECKED_FABRICATION_FROM_POINT) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`depth:num`; `ty:kexpr`; `tt:kexpr`; `u:klevel`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_PROP_POINT_FUEL THEN MAP_EVERY EXISTS_TAC [`fuel:num`; `r:num->source_calls`; `limit:num`; `tt:kexpr`; `u:klevel`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_PREPARE_MAJOR_SOUND = prove
 (`!S cval env phi mode r d c rules e e'. SetTheory S /\ GradedEnvModel S env cval /\
    (!a b. source_call_whnf r env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_majorToCtor mode r env d c rules a = INR b ==> source_redClaim S cval env phi d a b) /\
    source_prepareMajor mode r env d c rules e = INR e' ==> source_redClaim S cval env phi d e e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_prepareMajor mode r env d c rules e = INR e'` THEN REWRITE_TAC[SOURCE_PREPARE_MAJOR] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS] THENL
   [DISCH_THEN(X_CHOOSE_THEN `majorK:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THENL
     [DISCH_TAC THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `majorK:kexpr` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC SOURCE_LIT_MAJOR_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `majorE:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    SUBGOAL_THEN `source_redClaim S cval env phi d e majorE` ASSUME_TAC THENL
     [UNDISCH_TAC `(if source_isStrLit e then INR e else source_majorToCtor mode r env d c rules e) = INR majorE` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[SOURCE_RED_REFL]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"] THENL
     [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `major0:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `major1:kexpr` STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN `source_redClaim S cval env phi d major0 major1` ASSUME_TAC THENL
       [MATCH_MP_TAC SOURCE_LIT_MAJOR_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[SOURCE_RED_TRANS]]]);;
let source_major_sound_theorems = [
 "SOURCE_IO_PROP_POINT_AT",SOURCE_IO_PROP_POINT_AT;
 "SOURCE_POINT_RESCUE_RED",SOURCE_POINT_RESCUE_RED;
 "SOURCE_CHECKED_FABRICATION_SUCCESS",SOURCE_CHECKED_FABRICATION_SUCCESS;
 "SOURCE_CHECKED_FABRICATION_FROM_POINT",SOURCE_CHECKED_FABRICATION_FROM_POINT;
 "SOURCE_CHECKED_FABRICATION_FUEL",SOURCE_CHECKED_FABRICATION_FUEL;
 "SOURCE_PREPARE_MAJOR_SOUND",SOURCE_PREPARE_MAJOR_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE MAJOR SOUND VERIFIED] %s\n%!" name) source_major_sound_theorems;;
