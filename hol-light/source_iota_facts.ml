(* Successful iota execution exposes the actual stored rule and all checks.
   These are execution facts, not assumptions about rule interpretation. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_iota;;
let SOURCE_SELECTED_RULE_STORED = prove
 (`!rules c rl. source_findRecRule rules c = SOME rl ==> MEM rl rules /\ rr_ctor rl = c`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FIND_REC_RULE; MEM; distinctness "option"] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_CONST_HEAD_OPTION_SUCCESS = prove
 (`!head f out. (match head with EConst c us -> (f:kname->klevel list->source_error+kexpr option) c us | _ -> INR NONE) = INR (SOME out) <=>
    ?c us. head = EConst c us /\ f c us = INR (SOME out)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[injectivity "sum"; distinctness "option"; injectivity "kexpr"; distinctness "kexpr"] THEN MESON_TAC[]);;
let SOURCE_CTOR_LOOKUP_OPTION_SUCCESS = prove
 (`!found f out. (match found with SOME (CICtor cv np nf) -> (f:constant_val->num->num->source_error+kexpr option) cv np nf | _ -> INR NONE) = INR (SOME out) <=>
    ?cv np nf. found = SOME (CICtor cv np nf) /\ f cv np nf = INR (SOME out)`,
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[distinctness "option"; injectivity "sum"];
    X_GEN_TAC `ci:constant_info` THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ci:constant_info` (cases "constant_info")) THEN
    REWRITE_TAC[distinctness "option"; injectivity "option"; injectivity "sum"; distinctness "constant_info"; injectivity "constant_info"] THEN MESON_TAC[]]);;
let SOURCE_REC_LOOKUP_OPTION_SUCCESS = prove
 (`!found f out. (match found with SOME (CIRec cv mI rP rules) -> (f:constant_val->num->num->rec_rule list->source_error+kexpr option) cv mI rP rules | _ -> INR NONE) = INR (SOME out) <=>
    ?cv mI rP rules. found = SOME (CIRec cv mI rP rules) /\ f cv mI rP rules = INR (SOME out)`,
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[distinctness "option"; injectivity "sum"];
    X_GEN_TAC `ci:constant_info` THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ci:constant_info` (cases "constant_info")) THEN
    REWRITE_TAC[distinctness "option"; injectivity "option"; injectivity "sum"; distinctness "constant_info"; injectivity "constant_info"] THEN MESON_TAC[]]);;
let SOURCE_RULE_LOOKUP_OPTION_SUCCESS = prove
 (`!found f out. (match found with SOME rl -> (f:rec_rule->source_error+kexpr option) rl | NONE -> INR NONE) = INR (SOME out) <=>
    ?rl. found = SOME rl /\ f rl = INR (SOME out)`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[distinctness "option"; injectivity "option"; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_OPTION_GUARD_SUCCESS = prove
 (`!p v out. (if p then (v:source_error+kexpr option) else INR NONE) = INR (SOME out) <=> p /\ v = INR (SOME out)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"; distinctness "option"]);;
let SOURCE_OPTION_BOOL_BIND_SUCCESS = prove
 (`!v. !e:kexpr. !out. source_bind (v:source_error+bool) (\ok. if ok then INR (SOME e) else INR NONE) = INR (SOME out) <=> v = INR T /\ out = e`,
  REWRITE_TAC[SOURCE_BIND_SUCCESS; SOURCE_OPTION_GUARD_SUCCESS; injectivity "sum"; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_IOTA_PREPARED_SUCCESS = prove
 (`!mode r env d cv mI rP rules us args major out.
    source_iotaPrepared mode r env d cv mI rP rules us args major = INR (SOME out) <=>
    ?cj usj cvj np nf rl. getAppFn major = EConst cj usj /\ Env_find env cj = SOME (CICtor cvj np nf) /\
      source_findRecRule rules cj = SOME rl /\ LENGTH (getAppArgs major) = rr_ctorParams rl + rr_nfields rl /\
      source_fireCheck mode r env d cv mI rP rl cvj us usj args (getAppArgs major) = INR T /\
      out = mkAppN (source_instantiateLevels (cv_lparams cv) us (rr_rhs rl))
        (APPEND (rule_take rP args) (rule_drop (rr_ctorParams rl) (getAppArgs major)))`,
  REWRITE_TAC[SOURCE_IOTA_PREPARED; SOURCE_CONST_HEAD_OPTION_SUCCESS; SOURCE_CTOR_LOOKUP_OPTION_SUCCESS;
    SOURCE_RULE_LOOKUP_OPTION_SUCCESS; LET_DEF; LET_END_DEF; SOURCE_OPTION_GUARD_SUCCESS; SOURCE_OPTION_BOOL_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_IOTA_REC_SUCCESS = prove
 (`!mode r prepare env d e out. source_iotaRec mode r prepare env d e = INR (SOME out) <=>
    ?c us cv mI rP rules major. getAppFn e = EConst c us /\ Env_find env c = SOME (CIRec cv mI rP rules) /\
      LENGTH (getAppArgs e) = mI+1 /\ LENGTH us = LENGTH (cv_lparams cv) /\ ~(source_peelPis (mI+1) (cv_type cv) = NONE) /\
      prepare env d c rules (source_nth mI (getAppArgs e)) = INR major /\
      source_iotaPrepared mode r env d cv mI rP rules us (getAppArgs e) major = INR (SOME out)`,
  REWRITE_TAC[SOURCE_IOTA_REC; SOURCE_CONST_HEAD_OPTION_SUCCESS; SOURCE_REC_LOOKUP_OPTION_SUCCESS;
    LET_DEF; LET_END_DEF; SOURCE_OPTION_GUARD_SUCCESS; SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let source_iota_facts_theorems = [
 "SOURCE_SELECTED_RULE_STORED",SOURCE_SELECTED_RULE_STORED;
 "SOURCE_CONST_HEAD_OPTION_SUCCESS",SOURCE_CONST_HEAD_OPTION_SUCCESS;
 "SOURCE_CTOR_LOOKUP_OPTION_SUCCESS",SOURCE_CTOR_LOOKUP_OPTION_SUCCESS;
 "SOURCE_REC_LOOKUP_OPTION_SUCCESS",SOURCE_REC_LOOKUP_OPTION_SUCCESS;
 "SOURCE_RULE_LOOKUP_OPTION_SUCCESS",SOURCE_RULE_LOOKUP_OPTION_SUCCESS;
 "SOURCE_OPTION_GUARD_SUCCESS",SOURCE_OPTION_GUARD_SUCCESS;
 "SOURCE_OPTION_BOOL_BIND_SUCCESS",SOURCE_OPTION_BOOL_BIND_SUCCESS;
 "SOURCE_IOTA_PREPARED_SUCCESS",SOURCE_IOTA_PREPARED_SUCCESS;
 "SOURCE_IOTA_REC_SUCCESS",SOURCE_IOTA_REC_SUCCESS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IOTA FACTS VERIFIED] %s\n%!" name) source_iota_facts_theorems;;
