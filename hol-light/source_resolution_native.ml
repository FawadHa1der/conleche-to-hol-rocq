(* Native outputs obtain their raw support from the accepted operation
   guards. The executing environment can extend the support environment. *)
open Con_leche;;
open Source_resolution_literals;;
let SOURCE_GROUND_PIN_RESOLVED = prove
 (`!env n ty. source_natGroundPin env n ty ==> source_resolved env n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_GROUND_PIN;SOURCE_RESOLVED] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find env n`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"]);;
let SOURCE_NAT_RESULT_RESOLVES = prove
 (`!support c a b v. source_natOpGuard support c /\ source_natOpResult c a b=SOME v ==>
   source_constsResolve support v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_natLitSupported support` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_OP_GUARD];ALL_TAC] THEN
  SUBGOAL_THEN `c=source_natBeqName \/ c=source_natBleName ==>
   source_resolved support source_boolTrueName /\ source_resolved support source_boolFalseName` ASSUME_TAC THENL
   [DISCH_THEN DISJ_CASES_TAC THEN UNDISCH_TAC `source_natOpGuard support c` THEN ASM_REWRITE_TAC[SOURCE_NAT_OP_GUARD] THEN
    MESON_TAC[SOURCE_GROUND_PIN_RESOLVED];ALL_TAC] THEN
  UNDISCH_TAC `source_natOpResult c a b=SOME v` THEN REWRITE_TAC[SOURCE_NAT_OP_RESULT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";injectivity "option"]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRY(MATCH_MP_TAC SOURCE_NAT_GUARD_RESOLVES THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN ASM_MESON_TAC[]);;
let SOURCE_RESOLUTION_NATIVE = new_definition
 `source_resolutionNative support env <=>
   (source_natLitSupported env ==> source_natLitSupported support) /\
   (!c. MEM c source_natBinaryNames /\ source_natOpStored env c ==> source_natOpGuard support c)`;;
let SOURCE_NATIVE_RESOLVES = prove
 (`!support env r d e out. source_resolutionNative support env /\
   source_reduceNat r env d e=INR(SOME out) ==> source_constsResolve support out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`r:source_calls`;`env:kenv`;`d:num`;`out:kexpr`]SOURCE_NATIVE_DISPATCH_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `a:kexpr` SUBST_ALL_TAC))
   (X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `a:kexpr`(X_CHOOSE_THEN `b:kexpr` SUBST_ALL_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_NATIVE_UNARY_SUCCESS;SOURCE_RESOLUTION_NATIVE;SOURCE_NAT_GUARD_RESOLVES];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`d:num`;`c:kname`;`a:kexpr`;`b:kexpr`;`out:kexpr`]SOURCE_NATIVE_BINARY_SUCCESS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a':kexpr`(X_CHOOSE_THEN `b':kexpr`(X_CHOOSE_THEN `n1:num`(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC)))))) THEN
    MATCH_MP_TAC SOURCE_NAT_RESULT_RESOLVES THEN MAP_EVERY EXISTS_TAC[`c:kname`;`n1:num`;`n2:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RESOLUTION_NATIVE]]);;
let SOURCE_NATIVE_CERTIFIED_RESOLUTION = prove
 (`!S cval env. source_natCertified S cval env /\ source_wfCertified S cval env ==>
   source_resolutionNative env env`,
  REWRITE_TAC[SOURCE_RESOLUTION_NATIVE] THEN MESON_TAC[SOURCE_NATIVE_CERTIFIED_PINS]);;
let SOURCE_FORMERS_RESERVED_LOOKUP = prove
 (`!cvs env p isRec i n. ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)cvs /\ MEM n source_reservedBasisNames ==>
   Env_find(source_consBlockInds p isRec cvs i env)n=Env_find env n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FORMERS_LOOKUP_OTHER THEN
  REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_FORMERS_NAT_GUARD_REFLECT = prove
 (`!cvs env p isRec i. ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)cvs ==>
   (source_natLitSupported(source_consBlockInds p isRec cvs i env) <=> source_natLitSupported env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. MEM n source_reservedBasisNames ==>
    Env_find(source_consBlockInds p isRec cvs i env)n=Env_find env n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_RESERVED_LOOKUP];
    ASM_SIMP_TAC[SOURCE_NAT_SUPPORTED;SOURCE_RESERVED_BASIS_NAMES;MEM]]);;
let SOURCE_FORMERS_NATIVE_RESOLUTION = prove
 (`!cvs S cval env p isRec i. source_natCertified S cval env /\ source_wfCertified S cval env /\
   ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)cvs ==>
   source_resolutionNative env(source_consBlockInds p isRec cvs i env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RESOLUTION_NATIVE] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_NAT_GUARD_REFLECT];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_natOpStored env c` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FORMERS_NATIVE_REFLECT];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`c:kname`]SOURCE_NATIVE_CERTIFIED_PINS) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;
let source_resolution_native_theorems=[
 "SOURCE_GROUND_PIN_RESOLVED",SOURCE_GROUND_PIN_RESOLVED;
 "SOURCE_NAT_RESULT_RESOLVES",SOURCE_NAT_RESULT_RESOLVES;
 "SOURCE_NATIVE_RESOLVES",SOURCE_NATIVE_RESOLVES;
 "SOURCE_NATIVE_CERTIFIED_RESOLUTION",SOURCE_NATIVE_CERTIFIED_RESOLUTION;
 "SOURCE_FORMERS_RESERVED_LOOKUP",SOURCE_FORMERS_RESERVED_LOOKUP;
 "SOURCE_FORMERS_NAT_GUARD_REFLECT",SOURCE_FORMERS_NAT_GUARD_REFLECT;
 "SOURCE_FORMERS_NATIVE_RESOLUTION",SOURCE_FORMERS_NATIVE_RESOLUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION NATIVE VERIFIED] %s\n%!" name)source_resolution_native_theorems;;
