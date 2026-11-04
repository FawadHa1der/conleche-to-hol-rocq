(* Native execution preserves the actual typed application spine. Successor
   needs no arithmetic service: its law follows from the installed signature
   and literal interpretation. Binary declarations carry their stored laws. *)
open Con_leche;;
open Source_native;;
open Source_native_values;;
open Source_argument;;
open Source_full;;
open Source_defeq;;
let SOURCE_NATIVE_UNARY_SUCCESS = prove
 (`!r env d c a out. source_reduceNat r env d (EApp (EConst c []) a)=INR (SOME out) ==>
    c=natSuccName /\ source_natLitSupported env /\
    ?a' n. source_call_whnf r env d a=INR a' /\ source_rawNatLit a'=SOME n /\ out=ELit (LitNat (SUC n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_NAT] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"; distinctness "option"] THEN
  STRIP_TAC THEN MP_TAC(ISPEC `source_rawNatLit x` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (X_CHOOSE_THEN `n:num` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"; injectivity "option"; distinctness "option"; GSYM ADD1]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_NATIVE_UNARY_SOUND = prove
 (`!S cval r env phi d c a out. SetTheory S /\ GradedEnvModel S env cval /\
    (!e e'. source_call_whnf r env d e=INR e' ==> source_redClaim S cval env phi d e e') /\
    source_reduceNat r env d (EApp (EConst c []) a)=INR (SOME out) ==>
    source_redClaim S cval env phi d (EApp (EConst c []) a) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`d:num`;`c:kname`;`a:kexpr`;`out:kexpr`] SOURCE_NATIVE_UNARY_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a':kexpr` (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `EApp (EConst natSuccName []) a'` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_ARGUMENT THEN MAP_EVERY EXISTS_TAC [`EConst natName []`;`EConst natName []`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_NATIVE_SUCC_TYPE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_NATIVE_RAW_TYPE THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    MATCH_MP_TAC SOURCE_NATIVE_SUCC_RAW_REDUCTION THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NATIVE_BINARY_COD = new_definition
 `source_nativeBinaryCod c = EConst (if c=source_natBeqName \/ c=source_natBleName then source_boolName else natName) []`;;
let SOURCE_NATIVE_SIGNATURES = new_definition
 `source_nativeSignatures S cval env phi <=> !c. MEM c source_natBinaryNames /\ source_natOpStored env c ==>
    source_natLitSupported env /\ !d. source_fullClaim S cval env phi d (EConst c [])
      (EForall (EConst natName []) (EForall (EConst natName []) (source_nativeBinaryCod c)))`;;
let SOURCE_NATIVE_GROUND_VALUES = new_definition
 `source_nativeGroundValues S cval env <=> !c a b out. MEM c source_natBinaryNames /\ source_natOpStored env c /\
    source_natOpResult c a b=SOME out ==> !phi rho.
    GradedDenoted S cval env out phi rho /\
    interp S cval env (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b))) phi rho=interp S cval env out phi rho`;;
let SOURCE_NATIVE_RESULT_CLOSED = prove
 (`!c a b out. source_natOpResult c a b=SOME out ==> source_fvarRange out=0 /\ source_bvarBound out=0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_OP_RESULT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"; injectivity "option"]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND]);;
let SOURCE_NATIVE_PARTIAL_TYPE = prove
 (`!S cval env phi d c n. SetTheory S /\ GradedEnvModel S env cval /\ source_nativeSignatures S cval env phi /\
    MEM c source_natBinaryNames /\ source_natOpStored env c ==>
    source_fullClaim S cval env phi d (EApp (EConst c []) (ELit (LitNat n)))
      (EForall (EConst natName []) (source_nativeBinaryCod c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_natLitSupported env /\ source_fullClaim S cval env phi d (EConst c [])
      (EForall (EConst natName []) (EForall (EConst natName []) (source_nativeBinaryCod c)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NATIVE_SIGNATURES]; ALL_TAC] THEN
  SUBGOAL_THEN `EForall (EConst natName []) (source_nativeBinaryCod c)=
    source_inst1 (ELit (LitNat n)) 0 (EForall (EConst natName []) (source_nativeBinaryCod c))` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_NATIVE_BINARY_COD; SOURCE_INST1]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FULL_APPLICATION THEN MAP_EVERY EXISTS_TAC
   [`EForall (EConst natName []) (EForall (EConst natName []) (source_nativeBinaryCod c))`;`EConst natName []`;`EConst natName []`] THEN
  ASM_REWRITE_TAC[SOURCE_RED_REFL; SOURCE_DEFEQ_REFL] THEN MATCH_MP_TAC SOURCE_NAT_FULL_CLAIM THEN ASM_REWRITE_TAC[]);;
let SOURCE_NATIVE_BINARY_GROUND = prove
 (`!S cval env phi d c a b out. source_nativeGroundValues S cval env /\ MEM c source_natBinaryNames /\
    source_natOpStored env c /\ source_natOpResult c a b=SOME out ==>
    source_redClaim S cval env phi d (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b))) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_GRED_CLAIM THEN
  REWRITE_TAC[SOURCE_FVARRANGE; MAX; LE_REFL] THEN
  SUBGOAL_THEN `source_fvarRange out=0 /\ source_bvarBound out=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NATIVE_RESULT_CLOSED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GRedSem] THEN ASM_MESON_TAC[SOURCE_NATIVE_GROUND_VALUES]);;
let source_native_sound_theorems = [
 "SOURCE_NATIVE_UNARY_SUCCESS",SOURCE_NATIVE_UNARY_SUCCESS;
 "SOURCE_NATIVE_UNARY_SOUND",SOURCE_NATIVE_UNARY_SOUND;
 "SOURCE_NATIVE_RESULT_CLOSED",SOURCE_NATIVE_RESULT_CLOSED;
 "SOURCE_NATIVE_PARTIAL_TYPE",SOURCE_NATIVE_PARTIAL_TYPE;
 "SOURCE_NATIVE_BINARY_GROUND",SOURCE_NATIVE_BINARY_GROUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NATIVE SOUND VERIFIED] %s\n%!" name) source_native_sound_theorems;;
