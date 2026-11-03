(* These checked computations supplement the universal semantic proofs. *)
open Level_compare;;
let UC_RULES = [UC_SUBST_HEAD;UC_SUBST_GO;UC_SUBST;UC_COMBINING;UC_SIMPLIFY_IMAX;UC_SIMPLIFY;
  UC_AND;UC_OR;UC_BYCASES;UC_IMAXRULES;UC_REST;UC_LEQCORE;UC_LEQ;UC_EQUIV;UC_EQUIVLIST_HEAD;UC_EQUIVLIST;
  uParamName;vParamName;LENGTH;MAP;ARITH_EQ;ARITH_LT;ARITH_LE;ARITH_ADD;ARITH_SUC;ARITH_ZERO;
  injectivity "kname";distinctness "kname";injectivity "klevel";distinctness "klevel";
  injectivity "list";distinctness "list";injectivity "option";distinctness "option"];;
let UC_FUEL_CONV tm =
  let head,args = strip_comb tm in
  if is_const head && fst(dest_const head) = "uc_leqCore" && List.length args = 5 &&
    is_numeral (List.hd args) && not (List.hd args = `0`) then
    ((funpow 4 RATOR_CONV (RAND_CONV num_CONV)) THENC PURE_REWRITE_CONV[UC_LEQCORE]) tm
  else failwith "UC_FUEL_CONV";;
let UC_COMPSET = Compute.basic_compset();;
let () = Compute.add_thms UC_RULES UC_COMPSET;;
let () = Compute.set_skip UC_COMPSET `COND:bool->A->A->A` (Some 1);;
let () = Compute.add_conv (`uc_leqCore:num->klevel->klevel->num->num->bool option`,5,UC_FUEL_CONV) UC_COMPSET;;
let UC_COMPUTE_TAC = REPEAT(CHANGED_TAC
 (CONV_TAC(Compute.CBV_CONV UC_COMPSET) THEN
  REWRITE_TAC[injectivity "kname";distinctness "kname";injectivity "klevel";distinctness "klevel";
    injectivity "list";distinctness "list";injectivity "option";distinctness "option"] THEN CONV_TAC NUM_REDUCE_CONV));;
let uc_regressions = [
 "max_commutes",`uc_equiv (LMax (LParam uParamName) (LParam vParamName)) (LMax (LParam vParamName) (LParam uParamName)) = SOME T`;
 "imax_idempotent",`uc_equiv (LIMax (LParam uParamName) (LParam uParamName)) (LParam uParamName) = SOME T`;
 "imax_zero_parameter",`uc_equiv (LIMax (LSucc LZero) (LParam uParamName)) (LParam uParamName) = SOME T`;
 "common_successor",`uc_simplify (LMax (LSucc (LParam uParamName)) (LSucc (LParam vParamName))) = LSucc (LMax (LParam uParamName) (LParam vParamName))`;
 "unlisted_parameter",`uc_subst [uParamName] [LZero] (LParam vParamName) = LParam vParamName`;
 "distinct_parameters",`uc_equiv (LParam uParamName) (LParam vParamName) = SOME F`;
 "exhaustion_is_unknown",`uc_leqCore 0 LZero LZero 0 0 = NONE`;
 "max_fuel_exhaustion",`uc_leqCore 1 (LMax (LParam uParamName) (LParam vParamName)) (LParam uParamName) 0 0 = NONE`;
 "negative_offset",`uc_leqCore 1 (LParam uParamName) LZero 0 1 = SOME F`;
 "list_length_mismatch",`uc_equivList [LZero] [] = SOME F`
];;
let level_comparison_tests = List.map (fun (name,tm) ->
  let th = prove(tm,UC_COMPUTE_TAC) in
  if hyp th <> [] then failwith ("Open comparison regression " ^ name);
  Printf.printf "[UNIVERSE REGRESSION] %s\n%!" name; (name,th)) uc_regressions;;
