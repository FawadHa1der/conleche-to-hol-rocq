(* Zero and successor firing with identity preparation for constructor majors.
   The actual stored right-hand side is retained for the semantic rule law. *)
open Con_leche;;
open Nat_install;;
open Level_compare;;
open Level_zeroness;;
open Source_syntax;;
open Source_list_inst;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Plain_rule;;
open Nat_iota;;
open Source_iota;;
let source_nat_run_rewrites = [
 SOURCE_IOTA_REC; SOURCE_IOTA_PREPARED; SOURCE_IDENTITY_PREPARE; SOURCE_FIND_REC_RULE;
 SOURCE_FIRE_CHECK; SOURCE_REC_FIRE_COMPARANDS; SOURCE_IOTA_CASE3; SOURCE_IOTA_CTOR_NEVER_PROP;
 SOURCE_CAPS_NEVER_ZERO; SOURCE_PI_RESULT; SOURCE_PEEL_PIS; SOURCE_NTH;
 SOURCE_BIND_INR; SOURCE_VERIFIED_CHECKS; UC_SUBST_PW; UC_PW_BIND;
 mkAppN; getAppFn; getAppArgs; APPEND; LENGTH; MAP; rule_take; rule_drop;
 N_INSTALLED_LOOKUPS; n_recRaw; n_zeroRaw; n_succRaw; n_natRaw; n_natT; n_recType;
 cv_type; cv_lparams; rr_ctor; rr_k; rr_nfields; rr_ctorParams; rr_fire; rr_rhs; caps_sortZ;
 NAT_ZERO_RHS; NAT_SUCC_RHS; N_NAMES; FST; SND; LET_DEF; LET_END_DEF;
 distinctness "option"; injectivity "option"];;
let source_nat_run_tac = REPEAT GEN_TAC THEN REWRITE_TAC source_nat_run_rewrites THEN
 CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC ((List.map (fun n -> num_CONV (mk_small_numeral n)) [4;3;2;1]) @ source_nat_run_rewrites) THEN
 CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC source_nat_run_rewrites;;
let SOURCE_NAT_ZERO_FIRES = prove
 (`!r env d l motive z s.
    source_iotaRec SourceVerified r source_identityPrepare (n_installedEnv env) d
      (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) =
    INR (SOME (mkAppN (source_instantiateLevels [uParamName] [l] nat_zeroRhs) [motive;z;s]))`,
  source_nat_run_tac);;
let SOURCE_NAT_SUCC_FIRES = prove
 (`!r env d l motive z s n.
    source_iotaRec SourceVerified r source_identityPrepare (n_installedEnv env) d
      (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) =
    INR (SOME (mkAppN (source_instantiateLevels [uParamName] [l] nat_succRhs) [motive;z;s;n]))`,
  source_nat_run_tac);;
let source_iota_nat_theorems = ["SOURCE_NAT_ZERO_FIRES",SOURCE_NAT_ZERO_FIRES; "SOURCE_NAT_SUCC_FIRES",SOURCE_NAT_SUCC_FIRES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IOTA NAT VERIFIED] %s\n%!" name) source_iota_nat_theorems;;
