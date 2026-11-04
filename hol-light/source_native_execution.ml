(* Successful native execution, with first-then-second operand normalization
   and the source's positive decline for missing arithmetic capabilities. *)
open Con_leche;;
open Source_native;;
open Source_native_values;;
open Source_native_sound;;
open Source_argument;;
let SOURCE_NATIVE_BINARY_SUCCESS = prove
 (`!r env d c a b out. source_reduceNat r env d (EApp (EApp (EConst c []) a) b)=INR (SOME out) ==>
    MEM c source_natBinaryNames /\ source_natOpStored env c /\
    ?a' b' n1 n2. source_call_whnf r env d a=INR a' /\ source_rawNatLit a'=SOME n1 /\
      source_call_whnf r env d b=INR b' /\ source_rawNatLit b'=SOME n2 /\ source_natOpResult c n1 n2=SOME out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_NAT] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `source_rawNatLit x` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (X_CHOOSE_THEN `n1:num` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BIND_SUCCESS; injectivity "sum"; distinctness "option"]) THEN
    ASM_REWRITE_TAC[] THEN TRY(FIRST_X_ASSUM CONTR_TAC) THEN FIRST_X_ASSUM(X_CHOOSE_THEN `y:kexpr` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `source_rawNatLit y` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (X_CHOOSE_THEN `n2:num` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"; distinctness "option"]) THEN ASM_MESON_TAC[];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"; distinctness "option"] THEN
    STRIP_TAC THEN MP_TAC(ISPEC `source_rawNatLit x` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (X_CHOOSE_THEN `n1:num` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BIND_SUCCESS; injectivity "sum"; distinctness "option"]) THEN
    ASM_REWRITE_TAC[] THEN TRY(FIRST_X_ASSUM CONTR_TAC) THEN FIRST_X_ASSUM(X_CHOOSE_THEN `y:kexpr` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `source_rawNatLit y` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      (X_CHOOSE_THEN `n2:num` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL; distinctness "sum"; injectivity "sum"; distinctness "option"]) THEN ASM_MESON_TAC[]]);;
let SOURCE_NATIVE_NORMALIZE_RAW = prove
 (`!S cval r env phi d a a' n. source_natLitSupported env /\
    (!e e'. source_call_whnf r env d e=INR e' ==> source_redClaim S cval env phi d e e') /\
    source_call_whnf r env d a=INR a' /\ source_rawNatLit a'=SOME n ==>
    source_redClaim S cval env phi d a (ELit (LitNat n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `a':kexpr` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC SOURCE_NATIVE_RAW_REDUCTION THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NATIVE_BINARY_SOUND = prove
 (`!S cval r env phi d c a b out. SetTheory S /\ GradedEnvModel S env cval /\
    source_nativeSignatures S cval env phi /\ source_nativeGroundValues S cval env /\
    (!e e'. source_call_whnf r env d e=INR e' ==> source_redClaim S cval env phi d e e') /\
    source_reduceNat r env d (EApp (EApp (EConst c []) a) b)=INR (SOME out) ==>
    source_redClaim S cval env phi d (EApp (EApp (EConst c []) a) b) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`d:num`;`c:kname`;`a:kexpr`;`b:kexpr`;`out:kexpr`] SOURCE_NATIVE_BINARY_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a':kexpr` (X_CHOOSE_THEN `b':kexpr` (X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `source_natLitSupported env /\ source_fullClaim S cval env phi d (EConst c [])
    (EForall (EConst natName []) (EForall (EConst natName []) (source_nativeBinaryCod c)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NATIVE_SIGNATURES]; ALL_TAC] THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d a (ELit (LitNat n1)) /\
    source_redClaim S cval env phi d b (ELit (LitNat n2))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_NATIVE_NORMALIZE_RAW THENL
     [MAP_EVERY EXISTS_TAC [`r:source_calls`;`a':kexpr`]; MAP_EVERY EXISTS_TAC [`r:source_calls`;`b':kexpr`]] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `EApp (EApp (EConst c []) (ELit (LitNat n1))) b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_APPFN THEN MATCH_MP_TAC SOURCE_RED_ARGUMENT THEN MAP_EVERY EXISTS_TAC
     [`EConst natName []`;`EForall (EConst natName []) (source_nativeBinaryCod c)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NAT_FULL_CLAIM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `EApp (EApp (EConst c []) (ELit (LitNat n1))) (ELit (LitNat n2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_ARGUMENT THEN MAP_EVERY EXISTS_TAC [`EConst natName []`;`source_nativeBinaryCod c`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_NATIVE_PARTIAL_TYPE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_NAT_FULL_CLAIM THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SOURCE_NATIVE_BINARY_GROUND THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NATIVE_DISPATCH_SHAPE = prove
 (`!e r env d out. source_reduceNat r env d e=INR (SOME out) ==>
    (?c a. e=EApp (EConst c []) a) \/ (?c a b. e=EApp (EApp (EConst c []) a) b)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REDUCE_NAT; injectivity "sum"; distinctness "option"] THEN
  REPEAT(source_stuck_match_case_tac THEN REWRITE_TAC[injectivity "sum"; distinctness "option"]) THEN MESON_TAC[]);;
let SOURCE_NATIVE_BODY_SOUND = prove
 (`!S cval r env phi d e out. SetTheory S /\ GradedEnvModel S env cval /\
    source_nativeSignatures S cval env phi /\ source_nativeGroundValues S cval env /\
    (!a b. source_call_whnf r env d a=INR b ==> source_redClaim S cval env phi d a b) /\
    source_reduceNat r env d e=INR (SOME out) ==> source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:kexpr`;`r:source_calls`;`env:kenv`;`d:num`;`out:kexpr`] SOURCE_NATIVE_DISPATCH_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `c:kname` (X_CHOOSE_THEN `a:kexpr` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `c:kname` (X_CHOOSE_THEN `a:kexpr` (X_CHOOSE_THEN `b:kexpr` SUBST_ALL_TAC)))) THENL
   [MATCH_MP_TAC SOURCE_NATIVE_UNARY_SOUND; MATCH_MP_TAC SOURCE_NATIVE_BINARY_SOUND] THEN
  EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]);;
let source_native_execution_theorems = [
 "SOURCE_NATIVE_BINARY_SUCCESS",SOURCE_NATIVE_BINARY_SUCCESS;
 "SOURCE_NATIVE_NORMALIZE_RAW",SOURCE_NATIVE_NORMALIZE_RAW;
 "SOURCE_NATIVE_BINARY_SOUND",SOURCE_NATIVE_BINARY_SOUND;
 "SOURCE_NATIVE_DISPATCH_SHAPE",SOURCE_NATIVE_DISPATCH_SHAPE;
 "SOURCE_NATIVE_BODY_SOUND",SOURCE_NATIVE_BODY_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NATIVE EXECUTION VERIFIED] %s\n%!" name) source_native_execution_theorems;;
