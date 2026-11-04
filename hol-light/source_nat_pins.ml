(* Structural/WF Nat declaration guards from Kernel/CoreDefs.lean. These
   are installation checks, separate from the cheap reduction-time lookup. *)
open Con_leche;;
open Source_native;;
open Source_literals;;
let SOURCE_NAT_OP_NAMES = new_definition
 `source_natOpNames=[source_natPredName;source_natAddName;source_natSubName;source_natMulName;
   source_natPowName;source_natBeqName;source_natBleName]`;;
let SOURCE_NAT_OP_DEPS = new_definition
 `source_natOpDeps c =
   if c=source_natPredName then [source_natPredName] else
   if c=source_natAddName then [source_natAddName] else
   if c=source_natSubName then [source_natPredName;source_natSubName] else
   if c=source_natMulName then [source_natAddName;source_natMulName] else
   if c=source_natPowName then [source_natAddName;source_natMulName;source_natPowName] else
   if c=source_natBeqName then [source_natBeqName] else
   if c=source_natBleName then [source_natBleName] else
   if c=natDivName then [source_natPredName;source_natSubName;source_natBleName;natDivName] else
   if c=natModName then [source_natPredName;source_natSubName;source_natBleName;natModName] else
   if c=source_natGcdName then [source_natBleName;natModName;source_natGcdName] else
   if c=source_natLandName then [source_natAddName;source_natMulName;source_natBleName;natDivName;natModName;source_natLandName] else
   if c=source_natLorName then [source_natAddName;source_natSubName;source_natMulName;source_natBleName;natDivName;natModName;source_natLorName] else
   if c=source_natXorName then [source_natAddName;source_natMulName;source_natBleName;natDivName;natModName;source_natXorName] else
   if c=source_natShiftLeftName then [source_natSubName;source_natMulName;source_natBleName;source_natShiftLeftName] else
   if c=source_natShiftRightName then [source_natSubName;source_natBleName;natDivName;source_natShiftRightName] else []`;;
let SOURCE_NAT_MONO_DEF = new_definition
 `source_natMonoDef env n <=> match Env_find env n with SOME(CIDefn cv value hint) -> cv_lparams cv=[] | _ -> F`;;
let SOURCE_NAT_GROUND_PIN = new_definition
 `source_natGroundPin env n ty <=> match Env_find env n with SOME ci ->
    cv_lparams(toConstantVal ci)=[] /\ cv_type(toConstantVal ci)=ty | NONE -> F`;;
let SOURCE_NAT_OP_GUARD = new_definition
 `source_natOpGuard env c <=> source_natLitSupported env /\ ALL(source_natMonoDef env)(source_natOpDeps c) /\
   (if c=source_natBeqName \/ c=source_natBleName \/ MEM c source_natWfNames then
     source_natGroundPin env source_boolTrueName (EConst source_boolName []) /\
     source_natGroundPin env source_boolFalseName (EConst source_boolName []) else T)`;;
let SOURCE_NAT_OP_COD = new_definition
 `source_natOpCod env c e <=> if c=source_natBeqName \/ c=source_natBleName then
   e=EConst source_boolName [] /\ source_natGroundPin env source_boolName (ESort(LSucc LZero))
   else e=EConst natName []`;;
let SOURCE_NAT_OP_TYPE_PIN = new_definition
 `source_natOpTyPinned env c ty <=> if c=source_natPredName then
   (match ty with EForall dom body -> dom=EConst natName [] /\ source_natOpCod env c body | _ -> F)
   else (match ty with EForall dom (EForall dom2 body) ->
     dom=EConst natName [] /\ dom2=EConst natName [] /\ source_natOpCod env c body | _ -> F)`;;
let SOURCE_NAT_OP_STORED_OK = new_definition
 `source_natOpStoredOk env c <=> match Env_find env c with SOME(CIDefn cv value hint) ->
   cv_lparams cv=[] /\ source_natOpTyPinned env c (cv_type cv) | _ -> F`;;
let SOURCE_NAT_MONO_DEF_EXACT = prove
 (`!env n. source_natMonoDef env n <=> ?cv value hint. Env_find env n=SOME(CIDefn cv value hint) /\ cv_lparams cv=[]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_MONO_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find env n` (cases "option")) THEN REWRITE_TAC[distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[distinctness "constant_info"; injectivity "constant_info"; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_NAT_GROUND_PIN_EXACT = prove
 (`!env n ty. source_natGroundPin env n ty <=> ?ci. Env_find env n=SOME ci /\
   cv_lparams(toConstantVal ci)=[] /\ cv_type(toConstantVal ci)=ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_GROUND_PIN] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find env n` (cases "option")) THEN REWRITE_TAC[distinctness "option"; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_NAT_STORED_OK_EXACT = prove
 (`!env c. source_natOpStoredOk env c <=> ?cv value hint. Env_find env c=SOME(CIDefn cv value hint) /\
   cv_lparams cv=[] /\ source_natOpTyPinned env c (cv_type cv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_OP_STORED_OK] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find env c` (cases "option")) THEN REWRITE_TAC[distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[distinctness "constant_info"; injectivity "constant_info"; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_NAT_OP_DEPS_SELF = prove
 (`!c. MEM c source_natOpNames \/ MEM c source_natWfNames ==> MEM c (source_natOpDeps c)`,
  REWRITE_TAC[SOURCE_NAT_OP_NAMES; SOURCE_NAT_WF_NAMES; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC(SOURCE_NAT_OP_DEPS::MEM::source_native_name_rewrites));;
let SOURCE_NAT_GUARD_STORED = prove
 (`!env c. (MEM c source_natOpNames \/ MEM c source_natWfNames) /\ source_natOpGuard env c ==> source_natOpStored env c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_natMonoDef env c` MP_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_OP_DEPS_SELF; SOURCE_NAT_OP_GUARD; GSYM ALL_MEM];
    REWRITE_TAC[SOURCE_NAT_MONO_DEF_EXACT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_NAT_OP_STORED]]);;
let SOURCE_NAT_GUARD_LITERAL = prove
 (`!env c. source_natOpGuard env c ==> source_natLitSupported env`,
  SIMP_TAC[SOURCE_NAT_OP_GUARD]);;
let source_nat_pins_theorems = [
 "SOURCE_NAT_MONO_DEF_EXACT",SOURCE_NAT_MONO_DEF_EXACT;
 "SOURCE_NAT_GROUND_PIN_EXACT",SOURCE_NAT_GROUND_PIN_EXACT;
 "SOURCE_NAT_STORED_OK_EXACT",SOURCE_NAT_STORED_OK_EXACT;
 "SOURCE_NAT_OP_DEPS_SELF",SOURCE_NAT_OP_DEPS_SELF;
 "SOURCE_NAT_GUARD_STORED",SOURCE_NAT_GUARD_STORED;
 "SOURCE_NAT_GUARD_LITERAL",SOURCE_NAT_GUARD_LITERAL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT PINS VERIFIED] %s\n%!" name) source_nat_pins_theorems;;
