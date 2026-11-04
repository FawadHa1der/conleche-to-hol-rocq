(* Exact shared telescope operations used by the block installer. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_shape;;
let SOURCE_UNWRAP = new_recursive_definition option_RECURSION
 `(!kind site. source_unwrap kind site (NONE:A option)=(source_fail kind site:source_error+A)) /\
  (!kind site. !x:A. source_unwrap kind site(SOME x)=(INR x:source_error+A))`;;
let SOURCE_NTH_OPTION = new_definition
 `source_nthOption (xs:A list) i=if i<LENGTH xs then SOME(EL i xs) else NONE`;;
let SOURCE_FVAR_TYPE = new_definition
 `source_fvarTypeD e=match e with EFVar i ty -> ty | _ -> e`;;
let SOURCE_CLOSE_TELESCOPE = new_recursive_definition list_RECURSION
 `(!i body. source_closeTelescope [] i body=body) /\
  (!dom rest i body. source_closeTelescope(CONS dom rest)i body=
    EForall dom(source_abstract1 i 0(source_closeTelescope rest(SUC i)body)))`;;
let SOURCE_OPEN_PIS_FVARS = new_recursive_definition num_RECURSION
 `(!e i. source_openPisAtFvars 0 e i=SOME([],e)) /\
  (!n e i. source_openPisAtFvars(SUC n)e i=match e with
   EForall dom body -> source_optionMap(\q. (CONS(EFVar i dom)(FST q),SND q))
     (source_openPisAtFvars n(source_inst1(EFVar i dom)0 body)(SUC i)) | _ -> NONE)`;;
let SOURCE_WHNF_TELESCOPE = new_recursive_definition num_RECURSION
 `(!r env i e. source_whnfTelescope r env i 0 e=
    source_bind(source_call_whnf r env i e)(\e'. match e' with ESort s -> INR([],s) | _ -> source_fail SourceInvalid SourceFormerSort)) /\
  (!n r env i e. source_whnfTelescope r env i(SUC n)e=
    source_bind(source_call_whnf r env i e)(\e'. match e' with
     EForall dom body -> source_bind(source_whnfTelescope r env(SUC i)n(source_inst1(EFVar i dom)0 body))
       (\q. INR(CONS dom(FST q),SND q)) | _ -> source_fail SourceInvalid SourceFormerTelescope))`;;
let SOURCE_CHECK_SUM_TELE = new_definition
 `source_checkSumTele r env cv n cv0=match source_stripPis n(cv_type cv0) with
  SOME(ds,ESort s) -> INR(cv0,s)
  | _ -> source_bind(source_whnfTelescope r env 0 n(cv_type cv0))(\q.
    let cv'=MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope(FST q)0(ESort(SND q))) in
    source_bind(source_checkConstantVal r env cv')(\unused. INR(cv',SND q)))`;;
let SOURCE_CHECK_DOMS_AT = new_recursive_definition num_RECURSION
 `(!r env kind off fvs doms. source_checkDomsAt r env kind off fvs doms 0=INR T) /\
  (!j r env kind off fvs doms. source_checkDomsAt r env kind off fvs doms(SUC j)=
   source_bind(source_unwrap SourceInternal SourceDomainIndex(source_nthOption fvs j))(\a.
   source_bind(source_unwrap SourceInternal SourceDomainIndex(source_nthOption doms j))(\b.
   source_bind(source_call_defeq r env(off+j)(source_fvarTypeD a)b)(\ok.
   source_bind(source_guard ok kind SourceParameterMismatch)(\unused.
     source_checkDomsAt r env kind off fvs doms j)))))`;;
let SOURCE_UNWRAP_RUN = prove
 (`!kind site. !opt:A option. !x. source_unwrap kind site opt=INR x <=> opt=SOME x`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `opt:A option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_UNWRAP;SOURCE_FAIL;distinctness "sum";distinctness "option";injectivity "sum";injectivity "option"]);;
let SOURCE_NTH_OPTION_RUN = prove
 (`!xs:A list. !i x. source_nthOption xs i=SOME x <=> i<LENGTH xs /\ EL i xs=x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option"]);;
let SOURCE_OPEN_PIS_LENGTH = prove
 (`!n e i fvs body. source_openPisAtFvars n e i=SOME(fvs,body) ==> LENGTH fvs=n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `LENGTH(FST(q:kexpr list#kexpr))=n` ASSUME_TAC THENL
     [ASM_MESON_TAC[PAIR]; RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[LENGTH]]]);;
let SOURCE_WHNF_TELESCOPE_LENGTH = prove
 (`!n r env i e ds s. source_whnfTelescope r env i n e=INR(ds,s) ==> LENGTH ds=n`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_TELESCOPE;SOURCE_BIND_SUCCESS] THEN
    DISCH_THEN(X_CHOOSE_THEN `e':kexpr` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `e':kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum";PAIR_EQ] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_TELESCOPE;SOURCE_BIND_SUCCESS] THEN
    DISCH_THEN(X_CHOOSE_THEN `e':kexpr` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `e':kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#klevel` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `LENGTH(FST(q:kexpr list#klevel))=n` ASSUME_TAC THENL
     [ASM_MESON_TAC[PAIR]; ASM_MESON_TAC[LENGTH]]]);;
let SOURCE_SUM_TELE_SYNTACTIC = prove
 (`!r env cv n cv0 ds s. source_stripPis n(cv_type cv0)=SOME(ds,ESort s) ==>
   source_checkSumTele r env cv n cv0=INR(cv0,s)`,
  SIMP_TAC[SOURCE_CHECK_SUM_TELE]);;
let SOURCE_CHECK_DOMS_RUN = prove
 (`!n r env kind off fvs doms. source_checkDomsAt r env kind off fvs doms n=INR T <=>
   !j. j<n ==> j<LENGTH fvs /\ j<LENGTH doms /\
     source_call_defeq r env(off+j)(source_fvarTypeD(EL j fvs))(EL j doms)=INR T`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_DOMS_AT;LT];
    ASM_REWRITE_TAC[SOURCE_CHECK_DOMS_AT;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_NTH_OPTION_RUN;SOURCE_GUARD_RUN] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[LT_SUC_LE;LE_LT] THEN MESON_TAC[]]);;
let source_block_telescope_theorems = [
 "SOURCE_UNWRAP_RUN",SOURCE_UNWRAP_RUN;
 "SOURCE_NTH_OPTION_RUN",SOURCE_NTH_OPTION_RUN;
 "SOURCE_OPEN_PIS_LENGTH",SOURCE_OPEN_PIS_LENGTH;
 "SOURCE_WHNF_TELESCOPE_LENGTH",SOURCE_WHNF_TELESCOPE_LENGTH;
 "SOURCE_SUM_TELE_SYNTACTIC",SOURCE_SUM_TELE_SYNTACTIC;
 "SOURCE_CHECK_DOMS_RUN",SOURCE_CHECK_DOMS_RUN];;
let () = List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK TELESCOPE VERIFIED] %s\n%!" name)source_block_telescope_theorems;;
