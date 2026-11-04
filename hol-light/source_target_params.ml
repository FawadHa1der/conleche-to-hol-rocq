(* Class comparison under canonical parameter and temporary former variables. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_inference;;
open Source_quick;;
open Source_canon;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
let SOURCE_RESULT_MAP_M = new_recursive_definition list_RECURSION
 `(!f:A->source_error+B. source_resultMapM f []=INR []) /\
  (!x:A. !xs:A list. !f:A->source_error+B. source_resultMapM f(CONS x xs)=
   source_bind(f x)(\y. source_bind(source_resultMapM f xs)(\ys. INR(CONS y ys))))`;;
let SOURCE_TARGET_ABS = new_recursive_definition expr_RECURSION
 `(!names lvls holes i. source_targetAbs names lvls holes(EBVar i)=EBVar i) /\
  (!names lvls holes i ty. source_targetAbs names lvls holes(EFVar i ty)=EFVar i ty) /\
  (!names lvls holes s. source_targetAbs names lvls holes(ESort s)=ESort s) /\
  (!names lvls holes n us. source_targetAbs names lvls holes(EConst n us)=
   if us=lvls then match source_findIndex n names with SOME t -> source_getDefault holes t(EConst n us) | NONE -> EConst n us
   else EConst n us) /\
  (!names lvls holes a b. source_targetAbs names lvls holes(EApp a b)=EApp(source_targetAbs names lvls holes a)(source_targetAbs names lvls holes b)) /\
  (!names lvls holes a b. source_targetAbs names lvls holes(ELam a b)=ELam(source_targetAbs names lvls holes a)(source_targetAbs names lvls holes b)) /\
  (!names lvls holes a b. source_targetAbs names lvls holes(EForall a b)=EForall(source_targetAbs names lvls holes a)(source_targetAbs names lvls holes b)) /\
  (!names lvls holes a b c. source_targetAbs names lvls holes(ELet a b c)=ELet(source_targetAbs names lvls holes a)(source_targetAbs names lvls holes b)(source_targetAbs names lvls holes c)) /\
  (!names lvls holes l. source_targetAbs names lvls holes(ELit l)=ELit l) /\
  (!names lvls holes s i e. source_targetAbs names lvls holes(EProj s i e)=EProj s i(source_targetAbs names lvls holes e))`;;
let SOURCE_TARGET_HOLES = new_definition
 `source_targetHoles tys base=MAP(\t. EFVar(base+t)(source_getDefault tys t(EBVar 0)))(list_of_seq I(LENGTH tys))`;;
let SOURCE_ERASE_FVAR_TYS = new_definition
 `source_eraseFVarTys=source_replaceFVars(\i. SOME(EFVar i(ESort LZero)))`;;
let SOURCE_TARGET_CANON_PARAMS = new_definition
 `source_targetCanonParams pfvs=source_replaceFVars(source_nthOption pfvs)`;;
let SOURCE_TARGET_PARAMS_DEFEQ = new_recursive_definition list_RECURSION
 `(!r env d absM pfvs ys. source_targetParamsDefEq r env d absM pfvs [] ys=INR(ys=[])) /\
  (!a xs r env d absM pfvs ys. source_targetParamsDefEq r env d absM pfvs(CONS a xs)ys=
   match ys with [] -> INR F | CONS b rest ->
    if source_bvarBound a=0 /\ source_bvarBound b=0 /\ source_fvarRange a<=LENGTH pfvs /\ source_fvarRange b<=LENGTH pfvs then
     let a'=absM(source_targetCanonParams pfvs a) in let b'=absM(source_targetCanonParams pfvs b) in
     if a'=b' then source_targetParamsDefEq r env d absM pfvs xs rest else
      source_bind(source_call_infer r env d a')(\unused.
      source_bind(source_call_infer r env d b')(\unused.
      source_bind(source_call_defeq r env d a' b')(\ok.
       if ok then source_targetParamsDefEq r env d absM pfvs xs rest else INR F)))
    else INR F)`;;
let SOURCE_TARGET_CLASS_MATCH = new_definition
 `source_targetClassMatch r env p formerTys pfvs us ds lvls eds=
   if uc_equivList us lvls=SOME T then
    source_targetParamsDefEq r env(LENGTH pfvs+LENGTH formerTys)
     (source_targetAbs(source_memberNames p)(MAP LParam(source_blockLps p))(source_targetHoles formerTys(LENGTH pfvs)))pfvs ds eds
   else INR F`;;
let SOURCE_TARGET_MAJOR_NFS = new_recursive_definition list_RECURSION
 `(!r env p formerTys pfvs us ds ctors. source_targetMajorNfs r env p formerTys pfvs us ds ctors []=INR []) /\
  (!e es r env p formerTys pfvs us ds ctors. source_targetMajorNfs r env p formerTys pfvs us ds ctors(CONS e es)=
   source_bind(source_targetMajorNfs r env p formerTys pfvs us ds ctors es)(\rest.
    if EX(\c. cv_name(FST c)=source_nfCtor e)ctors then
     source_bind(source_targetClassMatch r env p formerTys pfvs us ds(source_nfLevels e)(source_nfArgs e))
      (\ok. INR(if ok then CONS e rest else rest)) else INR rest))`;;
let SOURCE_RESULT_MAP_M_LENGTH = prove
 (`!xs:A list. !f:A->source_error+B. !ys. source_resultMapM f xs=INR ys ==> LENGTH ys=LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RESULT_MAP_M;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[LENGTH]);;
let SOURCE_TARGET_HOLES_LENGTH = prove
 (`!tys base. LENGTH(source_targetHoles tys base)=LENGTH tys`,
  REWRITE_TAC[SOURCE_TARGET_HOLES;LENGTH_MAP;LENGTH_LIST_OF_SEQ]);;
let SOURCE_TARGET_PARAMS_LENGTH = prove
 (`!xs r env d absM pfvs ys. source_targetParamsDefEq r env d absM pfvs xs ys=INR T ==> LENGTH xs=LENGTH ys`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ;injectivity "sum"] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ] THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
    REWRITE_TAC[injectivity "sum"] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]) THEN
    REWRITE_TAC[SOURCE_BOOL_BIND_SUCCESS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[LENGTH]]);;
let SOURCE_TARGET_CLASS_MATCH_LEVELS = prove
 (`!r env p formerTys pfvs us ds lvls eds.
   source_targetClassMatch r env p formerTys pfvs us ds lvls eds=INR T ==>
   uc_equivList us lvls=SOME T /\ LENGTH ds=LENGTH eds`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_CLASS_MATCH] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[SOURCE_TARGET_PARAMS_LENGTH]);;
let source_target_params_theorems = [
 "SOURCE_RESULT_MAP_M_LENGTH",SOURCE_RESULT_MAP_M_LENGTH;
 "SOURCE_TARGET_HOLES_LENGTH",SOURCE_TARGET_HOLES_LENGTH;
 "SOURCE_TARGET_PARAMS_LENGTH",SOURCE_TARGET_PARAMS_LENGTH;
 "SOURCE_TARGET_CLASS_MATCH_LEVELS",SOURCE_TARGET_CLASS_MATCH_LEVELS];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TARGET PARAMS VERIFIED] %s\n%!" name)source_target_params_theorems;;
