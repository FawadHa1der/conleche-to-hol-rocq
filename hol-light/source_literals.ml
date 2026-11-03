(* Exact declaration-kind, universe-arity and type-shape guards from
   Kernel/CoreDefs.lean. List signatures use each declaration's own name. *)
open Con_leche;;
let SOURCE_STRING_NAME = new_definition `source_stringName = NStr NAnon [83;116;114;105;110;103]`;;
let SOURCE_MONO_TYPE = new_definition
 `source_monoType cv ty <=> cv_lparams cv = [] /\ cv_type cv = ty`;;
let SOURCE_OPT_GUARD = new_recursive_definition option_RECURSION
 `(source_optGuard p NONE <=> F) /\ (!ci. source_optGuard p (SOME ci) <=> p ci)`;;
let SOURCE_NAT_IND_INFO = new_recursive_definition constant_info_RECURSION
 `(!cv v h. source_natIndInfo (CIDefn cv v h) <=> F) /\
  (!cv. source_natIndInfo (CIAxiom cv) <=> F) /\
  (!cv. source_natIndInfo (CIThm cv) <=> F) /\
  (!cv caps. source_natIndInfo (CIIndAll cv caps) <=> source_monoType cv (ESort (LSucc LZero))) /\
  (!cv np nf. source_natIndInfo (CICtor cv np nf) <=> F) /\
  (!cv mj np rls. source_natIndInfo (CIRec cv mj np rls) <=> F)`;;
let SOURCE_NAT_ZERO_INFO = new_recursive_definition constant_info_RECURSION
 `(!cv v h. source_natZeroInfo (CIDefn cv v h) <=> F) /\
  (!cv. source_natZeroInfo (CIAxiom cv) <=> F) /\
  (!cv. source_natZeroInfo (CIThm cv) <=> F) /\
  (!cv caps. source_natZeroInfo (CIIndAll cv caps) <=> F) /\
  (!cv np nf. source_natZeroInfo (CICtor cv np nf) <=> source_monoType cv (EConst natName [])) /\
  (!cv mj np rls. source_natZeroInfo (CIRec cv mj np rls) <=> F)`;;
let SOURCE_NAT_SUCC_INFO = new_recursive_definition constant_info_RECURSION
 `(!cv v h. source_natSuccInfo (CIDefn cv v h) <=> F) /\
  (!cv. source_natSuccInfo (CIAxiom cv) <=> F) /\
  (!cv. source_natSuccInfo (CIThm cv) <=> F) /\
  (!cv caps. source_natSuccInfo (CIIndAll cv caps) <=> F) /\
  (!cv np nf. source_natSuccInfo (CICtor cv np nf) <=> source_monoType cv (EForall (EConst natName []) (EConst natName []))) /\
  (!cv mj np rls. source_natSuccInfo (CIRec cv mj np rls) <=> F)`;;
let SOURCE_NAT_SUPPORTED = new_definition
 `source_natLitSupported env <=> source_optGuard source_natIndInfo (Env_find env natName) /\
    source_optGuard source_natZeroInfo (Env_find env natZeroName) /\
    source_optGuard source_natSuccInfo (Env_find env natSuccName)`;;
let SOURCE_MONO_CONST_TYPE = new_definition
 `source_monoConstType ty ci <=> source_monoType (toConstantVal ci) ty`;;
let SOURCE_LIST_TYPE = new_definition
 `source_listType p = EForall (ESort (LSucc (LParam p))) (ESort (LSucc (LParam p)))`;;
let SOURCE_LIST_NIL_TYPE = new_definition
 `source_listNilType p = EForall (ESort (LSucc (LParam p))) (EApp (EConst listName [LParam p]) (EBVar 0))`;;
let SOURCE_LIST_CONS_TYPE = new_definition
 `source_listConsType p = EForall (ESort (LSucc (LParam p)))
    (EForall (EBVar 0) (EForall (EApp (EConst listName [LParam p]) (EBVar 1))
      (EApp (EConst listName [LParam p]) (EBVar 2))))`;;
let SOURCE_ONE_LEVEL_TYPE_HEAD = new_recursive_definition list_RECURSION
 `(source_oneLevelTypeHead ty cv [] <=> F) /\
  (!p ps. source_oneLevelTypeHead ty cv (CONS p ps) <=> ps = [] /\ cv_type cv = ty p)`;;
let SOURCE_ONE_LEVEL_TYPE = new_definition
 `source_oneLevelType ty ci <=> source_oneLevelTypeHead ty (toConstantVal ci) (cv_lparams (toConstantVal ci))`;;
let SOURCE_STRING_OF_LIST_TYPE = new_definition
 `source_stringOfListType = EForall (EApp (EConst listName [LZero]) (EConst charName [])) (EConst source_stringName [])`;;
let SOURCE_CHAR_OF_NAT_TYPE = new_definition
 `source_charOfNatType = EForall (EConst natName []) (EConst charName [])`;;
let SOURCE_STR_SUPPORTED = new_definition
 `source_strLitSupported env <=> source_natLitSupported env /\
    source_optGuard (source_monoConstType (ESort (LSucc LZero))) (Env_find env source_stringName) /\
    source_optGuard (source_monoConstType source_stringOfListType) (Env_find env stringOfListName) /\
    source_optGuard (source_oneLevelType source_listType) (Env_find env listName) /\
    source_optGuard (source_oneLevelType source_listNilType) (Env_find env listNilName) /\
    source_optGuard (source_oneLevelType source_listConsType) (Env_find env listConsName) /\
    source_optGuard (source_monoConstType (ESort (LSucc LZero))) (Env_find env charName) /\
    source_optGuard (source_monoConstType source_charOfNatType) (Env_find env charOfNatName)`;;
let SOURCE_OPT_GUARD_SPEC = prove
 (`!p ci. source_optGuard p ci <=> ?v. ci = SOME v /\ p v`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[SOURCE_OPT_GUARD; distinctness "option"; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_MONO_CONST_SPEC = prove
 (`!ty ci. source_monoConstType ty ci <=> cv_lparams (toConstantVal ci) = [] /\ cv_type (toConstantVal ci) = ty`,
  REWRITE_TAC[SOURCE_MONO_CONST_TYPE; SOURCE_MONO_TYPE]);;
let SOURCE_ONE_LEVEL_HEAD_SPEC = prove
 (`!ps ty cv. source_oneLevelTypeHead ty cv ps <=> ?p. ps = [p] /\ cv_type cv = ty p`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_ONE_LEVEL_TYPE_HEAD; NOT_CONS_NIL; CONS_11] THEN MESON_TAC[]);;
let SOURCE_ONE_LEVEL_SPEC = prove
 (`!ty ci. source_oneLevelType ty ci <=> ?p. cv_lparams (toConstantVal ci) = [p] /\ cv_type (toConstantVal ci) = ty p`,
  REWRITE_TAC[SOURCE_ONE_LEVEL_TYPE; SOURCE_ONE_LEVEL_HEAD_SPEC]);;
let SOURCE_NAT_IND_SPEC = prove
 (`!ci. source_natIndInfo ci <=> ?cv caps. ci = CIIndAll cv caps /\ source_monoType cv (ESort (LSucc LZero))`,
  MATCH_MP_TAC constant_info_INDUCT THEN REWRITE_TAC[SOURCE_NAT_IND_INFO; distinctness "constant_info"; injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_NAT_ZERO_SPEC = prove
 (`!ci. source_natZeroInfo ci <=> ?cv np nf. ci = CICtor cv np nf /\ source_monoType cv (EConst natName [])`,
  MATCH_MP_TAC constant_info_INDUCT THEN REWRITE_TAC[SOURCE_NAT_ZERO_INFO; distinctness "constant_info"; injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_NAT_SUCC_SPEC = prove
 (`!ci. source_natSuccInfo ci <=> ?cv np nf. ci = CICtor cv np nf /\ source_monoType cv (EForall (EConst natName []) (EConst natName []))`,
  MATCH_MP_TAC constant_info_INDUCT THEN REWRITE_TAC[SOURCE_NAT_SUCC_INFO; distinctness "constant_info"; injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_NAT_SUPPORTED_WF = prove
 (`!env. source_natLitSupported env ==> natLit_wf env`,
  REWRITE_TAC[SOURCE_NAT_SUPPORTED; SOURCE_OPT_GUARD_SPEC; SOURCE_NAT_ZERO_SPEC; SOURCE_NAT_SUCC_SPEC; SOURCE_MONO_TYPE; natLit_wf] THEN
  MESON_TAC[toConstantVal]);;
let SOURCE_ALTERNATE_NIL_PARAMETER = prove
 (`!p. source_oneLevelType source_listNilType (CICtor (MK_constant_val listNilName [p] (source_listNilType p)) 1 0)`,
  REWRITE_TAC[SOURCE_ONE_LEVEL_TYPE; SOURCE_ONE_LEVEL_TYPE_HEAD; toConstantVal; cv_lparams; cv_type]);;
let SOURCE_FORGED_NAT_AXIOM_REJECTED = prove
 (`!cv. ~source_natIndInfo (CIAxiom cv)`, REWRITE_TAC[SOURCE_NAT_IND_INFO]);;
let SOURCE_OPT_MONO_WF = prove
 (`!ci ty. source_optGuard (source_monoConstType ty) ci ==>
    ?v. ci = SOME v /\ cv_lparams (toConstantVal v) = []`,
  REWRITE_TAC[SOURCE_OPT_GUARD_SPEC; SOURCE_MONO_CONST_SPEC] THEN MESON_TAC[]);;
let SOURCE_OPT_ONE_WF = prove
 (`!ci ty. source_optGuard (source_oneLevelType ty) ci ==>
    ?v. ci = SOME v /\ LENGTH (cv_lparams (toConstantVal v)) = 1`,
  REWRITE_TAC[SOURCE_OPT_GUARD_SPEC; SOURCE_ONE_LEVEL_SPEC] THEN MESON_TAC[LENGTH; ONE]);;
let () = Printf.printf "[SOURCE LITERALS] SOURCE_STR_SUPPORTED_WF\n%!";;
let SOURCE_STR_SUPPORTED_WF = prove
 (`!env. source_strLitSupported env ==> strLit_wf env`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_STR_SUPPORTED] THEN STRIP_TAC THEN
  REWRITE_TAC[strLit_wf] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NAT_SUPPORTED_WF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?ci. Env_find env listNilName = SOME ci /\ LENGTH (cv_lparams (toConstantVal ci)) = 1`
    (X_CHOOSE_THEN `ciNil:constant_info` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_OPT_ONE_WF THEN EXISTS_TAC `source_listNilType` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?ci. Env_find env listConsName = SOME ci /\ LENGTH (cv_lparams (toConstantVal ci)) = 1`
    (X_CHOOSE_THEN `ciCons:constant_info` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_OPT_ONE_WF THEN EXISTS_TAC `source_listConsType` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?ci. Env_find env charName = SOME ci /\ cv_lparams (toConstantVal ci) = []`
    (X_CHOOSE_THEN `ciChar:constant_info` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_OPT_MONO_WF THEN EXISTS_TAC `ESort (LSucc LZero)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?ci. Env_find env charOfNatName = SOME ci /\ cv_lparams (toConstantVal ci) = []`
    (X_CHOOSE_THEN `ciOfNat:constant_info` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_OPT_MONO_WF THEN EXISTS_TAC `source_charOfNatType` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?ci. Env_find env stringOfListName = SOME ci /\ cv_lparams (toConstantVal ci) = []`
    (X_CHOOSE_THEN `ciStr:constant_info` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_OPT_MONO_WF THEN EXISTS_TAC `source_stringOfListType` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ciNil:constant_info`; `ciCons:constant_info`; `ciChar:constant_info`; `ciOfNat:constant_info`; `ciStr:constant_info`] THEN
  ASM_REWRITE_TAC[]);;
let source_literals_theorems = [
  "LEVEL_SUBST_GO_NIL_VALUES",LEVEL_SUBST_GO_NIL_VALUES;
  "LEVEL_SUBSTFN_ZERO_SINGLE",LEVEL_SUBSTFN_ZERO_SINGLE;
  "SOURCE_OPT_GUARD_SPEC",SOURCE_OPT_GUARD_SPEC;
  "SOURCE_MONO_CONST_SPEC",SOURCE_MONO_CONST_SPEC;
  "SOURCE_ONE_LEVEL_HEAD_SPEC",SOURCE_ONE_LEVEL_HEAD_SPEC;
  "SOURCE_ONE_LEVEL_SPEC",SOURCE_ONE_LEVEL_SPEC;
  "SOURCE_NAT_IND_SPEC",SOURCE_NAT_IND_SPEC;
  "SOURCE_NAT_ZERO_SPEC",SOURCE_NAT_ZERO_SPEC;
  "SOURCE_NAT_SUCC_SPEC",SOURCE_NAT_SUCC_SPEC;
  "SOURCE_NAT_SUPPORTED_WF",SOURCE_NAT_SUPPORTED_WF;
  "SOURCE_ALTERNATE_NIL_PARAMETER",SOURCE_ALTERNATE_NIL_PARAMETER;
  "SOURCE_FORGED_NAT_AXIOM_REJECTED",SOURCE_FORGED_NAT_AXIOM_REJECTED;
  "SOURCE_OPT_MONO_WF",SOURCE_OPT_MONO_WF;
  "SOURCE_OPT_ONE_WF",SOURCE_OPT_ONE_WF;
  "SOURCE_STR_SUPPORTED_WF",SOURCE_STR_SUPPORTED_WF;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE LITERALS VERIFIED] %s\n%!" name) source_literals_theorems;;
