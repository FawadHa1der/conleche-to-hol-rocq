(* Composition of the actual fast-proof and structure certificates. Positive
   fast-reader and installed structure laws are explicit remaining contracts. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_lambda;;
open Source_prop_read;;
open Source_certificates;;
let SOURCE_TERM_POINT = new_definition
 `source_termPoint S cval env phi d e <=> !Gamma rho.
    source_frame d e /\ source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d e rho /\ GradedDenoted S cval env (source_readAt d e) phi rho ==>
    interp S cval env (source_readAt d e) phi rho=st_pt S`;;
let SOURCE_POINT_DEFEQ = prove
 (`!S cval env phi d a b. source_termPoint S cval env phi d a ==> source_defeqClaim S cval env phi d a b`,
  REWRITE_TAC[SOURCE_TERM_POINT; SOURCE_DEFEQ_CLAIM] THEN MESON_TAC[]);;
let SOURCE_PROP_CERTIFICATE_SOUND = prove
 (`!S cval r env phi d a b.
    (!e. source_isProofFast env e ==> source_termPoint S cval env phi d e) /\
    (!x y. source_proofIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_propIrrel r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROP_IRREL] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[SOURCE_POINT_DEFEQ]);;
let SOURCE_BIND_OR_SUCCESS = prove
 (`!p:source_error+bool. !q:source_error+bool.
    source_bind p (\b. if b then INR T else q)=INR T ==> p=INR T \/ q=INR T`,
  REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:bool` THEN ASM_MESON_TAC[]);;
let SOURCE_STUCK_CERTIFICATE_SOUND = prove
 (`!S cval r env phi d a b.
    (!x y. source_structEtaCert r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_structUnitCert r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_proofIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_stuckIrrel r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_stuckIrrel r env d a b=INR T` THEN
  REWRITE_TAC[SOURCE_STUCK_IRREL] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_SYM THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN ASM_MESON_TAC[]);;
let source_certificate_sound_theorems = [
 "SOURCE_POINT_DEFEQ",SOURCE_POINT_DEFEQ;
 "SOURCE_PROP_CERTIFICATE_SOUND",SOURCE_PROP_CERTIFICATE_SOUND;
 "SOURCE_BIND_OR_SUCCESS",SOURCE_BIND_OR_SUCCESS;
 "SOURCE_STUCK_CERTIFICATE_SOUND",SOURCE_STUCK_CERTIFICATE_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE CERTIFICATE SOUND VERIFIED] %s\n%!" name) source_certificate_sound_theorems;;
