(* Complete stored declaration canonicalization, including rule metadata. *)
open Con_leche;;
open Source_canon;;
let SOURCE_REPLACE_RHS = new_definition
 `source_replaceRhs r e=MK_rec_ruleAll(rr_ctor r)(rr_nfields r)(rr_ctorParams r)(rr_fire r)e(rr_k r)(rr_eta r)`;;
let SOURCE_CANON_RULE = new_definition
 `source_canonRule m r=source_replaceRhs r (source_canonExpr m (rr_rhs r))`;;
let SOURCE_CANON_INFO = new_recursive_definition constant_info_RECURSION
 `(!cv. source_canonInfo(CIAxiom cv)=CIAxiom(source_canonVal cv)) /\
  (!cv v h. source_canonInfo(CIDefn cv v h)=CIDefn(source_canonVal cv)(source_canonExpr(source_canonNameMap(cv_lparams cv))v)h) /\
  (!cv. source_canonInfo(CIThm cv)=CIThm(source_canonVal cv)) /\
  (!cv caps. source_canonInfo(CIIndAll cv caps)=CIIndAll(source_canonVal cv)defaultIndCaps) /\
  (!cv np nf. source_canonInfo(CICtor cv np nf)=CICtor(source_canonVal cv)np nf) /\
  (!cv mi rp rules. source_canonInfo(CIRec cv mi rp rules)=CIRec(source_canonVal cv)mi rp(MAP(source_canonRule(source_canonNameMap(cv_lparams cv)))rules))`;;
let SOURCE_CANON_RULES_FAST = new_recursive_definition list_RECURSION
 `(!m m' rs'. source_canonRulesFast m m' [] rs' <=> rs'=[]) /\
  (!m m' r rs rs'. source_canonRulesFast m m' (CONS r rs) rs' <=> match rs' with
    [] -> F | CONS r' rest -> source_replaceRhs r (EBVar 0)=source_replaceRhs r' (EBVar 0) /\
      source_canonExprFast m m' (rr_rhs r) (rr_rhs r') /\ source_canonRulesFast m m' rs rest)`;;
let SOURCE_CANON_INFO_FAST = new_definition
 `source_canonInfoFast a b <=> match a,b with
    CIAxiom cv,CIAxiom cv' -> source_canonValFast cv cv'
  | CIDefn cv v h,CIDefn cv' v' h' -> source_canonValFast cv cv' /\
      source_canonExprFast (source_canonNameMap(cv_lparams cv)) (source_canonNameMap(cv_lparams cv')) v v' /\ h=h'
  | CIThm cv,CIThm cv' -> source_canonValFast cv cv'
  | CIIndAll cv caps,CIIndAll cv' caps' -> source_canonValFast cv cv'
  | CICtor cv np nf,CICtor cv' np' nf' -> source_canonValFast cv cv' /\ np=np' /\ nf=nf'
  | CIRec cv mi rp rs,CIRec cv' mi' rp' rs' -> source_canonValFast cv cv' /\ mi=mi' /\ rp=rp' /\
      source_canonRulesFast (source_canonNameMap(cv_lparams cv)) (source_canonNameMap(cv_lparams cv')) rs rs'
  | _ -> F`;;
let SOURCE_CANON_LIST_FAST = new_recursive_definition list_RECURSION
 `(!ys. source_canonListFast [] ys <=> ys=[]) /\
  (!x xs ys. source_canonListFast (CONS x xs) ys <=> match ys with
     [] -> F | CONS y rest -> source_canonInfoFast x y /\ source_canonListFast xs rest)`;;
let SOURCE_CANON_RULE_EXACT = prove
 (`!r r' m m'. source_replaceRhs r (EBVar 0)=source_replaceRhs r' (EBVar 0) /\
     source_canonExprFast m m' (rr_rhs r) (rr_rhs r') <=> source_canonRule m r=source_canonRule m' r'`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `r:rec_rule` (cases "rec_rule")) THEN
  STRUCT_CASES_TAC(ISPEC `r':rec_rule` (cases "rec_rule")) THEN
  REWRITE_TAC[SOURCE_REPLACE_RHS; SOURCE_CANON_RULE; SOURCE_CANON_EXPR_FAST_EXACT;
    rr_ctor; rr_nfields; rr_ctorParams; rr_fire; rr_rhs; rr_k; rr_eta; injectivity "rec_rule"] THEN ITAUT_TAC);;
let SOURCE_CANON_RULES_FAST_EXACT = prove
 (`!rs rs' m m'. source_canonRulesFast m m' rs rs' <=> MAP(source_canonRule m)rs=MAP(source_canonRule m')rs'`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `rs':rec_rule list` list_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_CANON_RULES_FAST; MAP; NOT_CONS_NIL; CONS_11] THEN
  MESON_TAC[SOURCE_CANON_RULE_EXACT]);;
let SOURCE_CANON_INFO_FAST_EXACT = prove
 (`!a b. source_canonInfoFast a b <=> source_canonInfo a=source_canonInfo b`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  STRUCT_CASES_TAC(ISPEC `b:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_CANON_INFO_FAST; SOURCE_CANON_INFO; SOURCE_CANON_VAL_FAST_EXACT;
    SOURCE_CANON_EXPR_FAST_EXACT; SOURCE_CANON_RULES_FAST_EXACT; injectivity "constant_info"; distinctness "constant_info"]);;
let SOURCE_CANON_LIST_FAST_EXACT = prove
 (`!xs ys. source_canonListFast xs ys <=> MAP source_canonInfo xs=MAP source_canonInfo ys`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:constant_info list` list_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_CANON_LIST_FAST; SOURCE_CANON_INFO_FAST_EXACT; MAP; NOT_CONS_NIL; CONS_11]);;
let SOURCE_CANON_INDUCTIVE_METADATA = prove
 (`!cv caps caps'. source_canonInfoFast (CIIndAll cv caps)(CIIndAll cv caps')`,
  REWRITE_TAC[SOURCE_CANON_INFO_FAST_EXACT; SOURCE_CANON_INFO]);;
let SOURCE_CANON_RULE_FIRE_PRESERVED = prove
 (`!m r. rr_fire(source_canonRule m r)=rr_fire r /\ rr_ctorParams(source_canonRule m r)=rr_ctorParams r /\
   rr_k(source_canonRule m r)=rr_k r /\ rr_eta(source_canonRule m r)=rr_eta r`,
  REWRITE_TAC[SOURCE_CANON_RULE; SOURCE_REPLACE_RHS; rr_fire; rr_ctorParams; rr_k; rr_eta]);;
let source_canon_info_theorems = [
 "SOURCE_CANON_RULE_EXACT",SOURCE_CANON_RULE_EXACT;
 "SOURCE_CANON_RULES_FAST_EXACT",SOURCE_CANON_RULES_FAST_EXACT;
 "SOURCE_CANON_INFO_FAST_EXACT",SOURCE_CANON_INFO_FAST_EXACT;
 "SOURCE_CANON_LIST_FAST_EXACT",SOURCE_CANON_LIST_FAST_EXACT;
 "SOURCE_CANON_INDUCTIVE_METADATA",SOURCE_CANON_INDUCTIVE_METADATA;
 "SOURCE_CANON_RULE_FIRE_PRESERVED",SOURCE_CANON_RULE_FIRE_PRESERVED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE CANON INFO VERIFIED] %s\n%!" name) source_canon_info_theorems;;
