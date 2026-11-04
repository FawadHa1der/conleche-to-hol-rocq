(* Literal/constructor operand normalization and the genuine successor law.
   These use stored source signatures and graded argument reduction. *)
open Con_leche;;
open Source_claims;;
open Source_literal_sound;;
open Source_literal_ops;;
open Source_argument;;
open Source_stuck_sound;;
let SOURCE_NATIVE_RAW_SHAPE = prove
 (`!e n. source_rawNatLit e=SOME n ==> e=ELit (LitNat n) \/ (n=0 /\ e=EConst natZeroName [])`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN GEN_TAC THEN
  REWRITE_TAC[SOURCE_RAW_NAT_LIT; distinctness "option"; injectivity "option"] THEN
  REPEAT(source_stuck_match_case_tac THEN REWRITE_TAC[distinctness "option"; injectivity "option"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"; injectivity "option"]) THEN ASM_MESON_TAC[]);;
let SOURCE_NATIVE_SUCC_TYPE = prove
 (`!S cval env phi d. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env ==>
    source_fullClaim S cval env phi d (EConst natSuccName []) (EForall (EConst natName []) (EConst natName []))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_GINFER_FULL THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND; PRE; MAX; LE_REFL] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; MAP] THEN ASM_MESON_TAC[SOURCE_NAT_GUARD]);;
let SOURCE_NATIVE_RAW_TYPE = prove
 (`!S cval env phi d e n. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env /\ source_rawNatLit e=SOME n ==>
    source_fullClaim S cval env phi d e (EConst natName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`e:kexpr`;`n:num`] SOURCE_NATIVE_RAW_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_NAT_FULL_CLAIM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_GINFER_FULL THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; MAP] THEN ASM_MESON_TAC[SOURCE_NAT_GUARD]);;
let SOURCE_NATIVE_ZERO_VALUE = prove
 (`!S cval env phi rho. source_natLitSupported env ==>
    interp S cval env (EConst natZeroName []) phi rho=interp S cval env (ELit (LitNat 0)) phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?ci. Env_find env natZeroName=SOME ci /\ cv_lparams (toConstantVal ci)=[]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD; SOURCE_MONO_DECL]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTERP_ECONST_SOME] THEN REWRITE_TAC[interp; interp_lit; interp_natLit]);;
let SOURCE_NATIVE_SUCC_VALUE = prove
 (`!S cval env phi rho n. source_natLitSupported env ==>
    interp S cval env (EApp (EConst natSuccName []) (ELit (LitNat n))) phi rho=
    interp S cval env (ELit (LitNat (SUC n))) phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?ci. Env_find env natSuccName=SOME ci /\ cv_lparams (toConstantVal ci)=[]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD; SOURCE_MONO_DECL]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (EConst natSuccName []) phi rho=cval natSuccName (Level_substFn phi [] [])` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTERP_ECONST_SOME]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[interp] THEN ASM_REWRITE_TAC[interp; interp_lit; interp_natLit]);;
let SOURCE_NATIVE_RAW_REDUCTION = prove
 (`!S cval env phi d e n. source_natLitSupported env /\ source_rawNatLit e=SOME n ==>
    source_redClaim S cval env phi d e (ELit (LitNat n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`e:kexpr`;`n:num`] SOURCE_NATIVE_RAW_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THENL
   [REWRITE_TAC[SOURCE_RED_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_GRED_CLAIM THEN REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND] THEN
  GEN_TAC THEN REWRITE_TAC[GRedSem; GradedDenoted; WellDenoted_lit] THEN
  ASM_MESON_TAC[SOURCE_NAT_SUPPORTED_WF; SOURCE_NATIVE_ZERO_VALUE]);;
let SOURCE_NATIVE_SUCC_LITERAL_REDUCTION = prove
 (`!S cval env phi d n. source_natLitSupported env ==>
    source_redClaim S cval env phi d (EApp (EConst natSuccName []) (ELit (LitNat n))) (ELit (LitNat (SUC n)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_GRED_CLAIM THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND; PRE; MAX; LE_REFL] THEN GEN_TAC THEN
  REWRITE_TAC[GRedSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GradedDenoted; WellDenoted_lit] THEN ASM_MESON_TAC[SOURCE_NAT_SUPPORTED_WF];
    MATCH_MP_TAC SOURCE_NATIVE_SUCC_VALUE THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NATIVE_SUCC_RAW_REDUCTION = prove
 (`!S cval env phi d e n. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env /\ source_rawNatLit e=SOME n ==>
    source_redClaim S cval env phi d (EApp (EConst natSuccName []) e) (ELit (LitNat (SUC n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN
  EXISTS_TAC `EApp (EConst natSuccName []) (ELit (LitNat n))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_ARGUMENT THEN MAP_EVERY EXISTS_TAC [`EConst natName []`;`EConst natName []`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_NATIVE_SUCC_TYPE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_NAT_FULL_CLAIM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_NATIVE_RAW_REDUCTION THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SOURCE_NATIVE_SUCC_LITERAL_REDUCTION THEN ASM_REWRITE_TAC[]]);;
let source_native_values_theorems = [
 "SOURCE_NATIVE_RAW_SHAPE",SOURCE_NATIVE_RAW_SHAPE;
 "SOURCE_NATIVE_SUCC_TYPE",SOURCE_NATIVE_SUCC_TYPE;
 "SOURCE_NATIVE_RAW_TYPE",SOURCE_NATIVE_RAW_TYPE;
 "SOURCE_NATIVE_ZERO_VALUE",SOURCE_NATIVE_ZERO_VALUE;
 "SOURCE_NATIVE_SUCC_VALUE",SOURCE_NATIVE_SUCC_VALUE;
 "SOURCE_NATIVE_RAW_REDUCTION",SOURCE_NATIVE_RAW_REDUCTION;
 "SOURCE_NATIVE_SUCC_LITERAL_REDUCTION",SOURCE_NATIVE_SUCC_LITERAL_REDUCTION;
 "SOURCE_NATIVE_SUCC_RAW_REDUCTION",SOURCE_NATIVE_SUCC_RAW_REDUCTION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NATIVE VALUES VERIFIED] %s\n%!" name) source_native_values_theorems;;
