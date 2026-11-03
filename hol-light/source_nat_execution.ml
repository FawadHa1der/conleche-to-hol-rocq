(* Actual source runIota, with its complete major preparation, fires the two
   installed Nat rules and satisfies the source-framed reduction claims. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_iota;;
open Source_iota_nat;;
open Source_nat_reduction;;
open Source_major;;
open Source_claims;;
open Nat_iota;;
let SOURCE_PREPARE_NAT_ZERO = prove
 (`!mode r env d c rules. source_prepareMajor mode r (n_installedEnv env) d c rules (EConst natZeroName []) = INR (EConst natZeroName [])`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PREPARE_CTOR THEN
  REWRITE_TAC[SOURCE_IS_CTOR_APP; getAppFn; N_INSTALLED_LOOKUPS; n_zeroRaw]);;
let SOURCE_PREPARE_NAT_SUCC = prove
 (`!mode r env d c rules n. source_prepareMajor mode r (n_installedEnv env) d c rules (EApp (EConst natSuccName []) n) = INR (EApp (EConst natSuccName []) n)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PREPARE_CTOR THEN
  REWRITE_TAC[SOURCE_IS_CTOR_APP; getAppFn; N_INSTALLED_LOOKUPS; n_succRaw]);;
let source_nat_execution_rewrites = SOURCE_RUN_IOTA :: SOURCE_PREPARE_NAT_ZERO :: SOURCE_PREPARE_NAT_SUCC :: source_nat_run_rewrites;;
let source_nat_execution_tac = REPEAT GEN_TAC THEN REWRITE_TAC source_nat_execution_rewrites THEN
 CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC ((List.map (fun n -> num_CONV (mk_small_numeral n)) [4;3;2;1]) @ source_nat_execution_rewrites) THEN
 CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC source_nat_execution_rewrites;;
let SOURCE_NAT_ZERO_RUN_FIRES = prove
 (`!r env d u m z s. source_runIota SourceVerified r (n_installedEnv env) d
    (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []]) =
    INR (SOME (mkAppN (source_instantiateLevels [uParamName] [u] nat_zeroRhs) [m;z;s]))`,
  source_nat_execution_tac);;
let SOURCE_NAT_SUCC_RUN_FIRES = prove
 (`!r env d u m z s n. source_runIota SourceVerified r (n_installedEnv env) d
    (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n]) =
    INR (SOME (mkAppN (source_instantiateLevels [uParamName] [u] nat_succRhs) [m;z;s;n]))`,
  source_nat_execution_tac);;
let SOURCE_NAT_ZERO_RUN_SOUND = prove
 (`!S cval env phi d u m z s r e'. SetTheory S /\
    source_runIota SourceVerified r (n_installedEnv env) d
      (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []]) = INR (SOME e') ==>
    source_redClaim S (n_recVal S cval) (n_installedEnv env) phi d
      (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []]) e'`,
  REWRITE_TAC[SOURCE_NAT_ZERO_RUN_FIRES; injectivity "sum"; injectivity "option"] THEN
  MESON_TAC[SOURCE_NAT_ZERO_RED; NAT_INSTALLED_INTERPRETATION]);;
let SOURCE_NAT_SUCC_RUN_SOUND = prove
 (`!S cval env phi d u m z s n r e'. SetTheory S /\
    source_runIota SourceVerified r (n_installedEnv env) d
      (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n]) = INR (SOME e') ==>
    source_redClaim S (n_recVal S cval) (n_installedEnv env) phi d
      (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n]) e'`,
  REWRITE_TAC[SOURCE_NAT_SUCC_RUN_FIRES; injectivity "sum"; injectivity "option"] THEN
  MESON_TAC[SOURCE_NAT_SUCC_RED; NAT_INSTALLED_INTERPRETATION]);;
let source_nat_execution_theorems = [
 "SOURCE_PREPARE_NAT_ZERO",SOURCE_PREPARE_NAT_ZERO; "SOURCE_PREPARE_NAT_SUCC",SOURCE_PREPARE_NAT_SUCC;
 "SOURCE_NAT_ZERO_RUN_FIRES",SOURCE_NAT_ZERO_RUN_FIRES; "SOURCE_NAT_SUCC_RUN_FIRES",SOURCE_NAT_SUCC_RUN_FIRES;
 "SOURCE_NAT_ZERO_RUN_SOUND",SOURCE_NAT_ZERO_RUN_SOUND; "SOURCE_NAT_SUCC_RUN_SOUND",SOURCE_NAT_SUCC_RUN_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT EXECUTION VERIFIED] %s\n%!" name) source_nat_execution_theorems;;
