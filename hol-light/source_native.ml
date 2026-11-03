(* Exact native dispatcher and operand order from the pinned core. Arithmetic
   laws of accepted operation declarations are proved separately. *)
open Con_leche;;
open Source_literals;;
open Source_inference;;
open Source_literal_ops;;
open Source_nat_arithmetic;;
let SOURCE_NAT_PRED_NAME = new_definition `source_natPredName = NStr natName [112;114;101;100]`;;
let SOURCE_NAT_ADD_NAME = new_definition `source_natAddName = NStr natName [97;100;100]`;;
let SOURCE_NAT_SUB_NAME = new_definition `source_natSubName = NStr natName [115;117;98]`;;
let SOURCE_NAT_MUL_NAME = new_definition `source_natMulName = NStr natName [109;117;108]`;;
let SOURCE_NAT_POW_NAME = new_definition `source_natPowName = NStr natName [112;111;119]`;;
let SOURCE_NAT_BEQ_NAME = new_definition `source_natBeqName = NStr natName [98;101;113]`;;
let SOURCE_NAT_BLE_NAME = new_definition `source_natBleName = NStr natName [98;108;101]`;;
let SOURCE_NAT_GCD_NAME = new_definition `source_natGcdName = NStr natName [103;99;100]`;;
let SOURCE_NAT_LAND_NAME = new_definition `source_natLandName = NStr natName [108;97;110;100]`;;
let SOURCE_NAT_LOR_NAME = new_definition `source_natLorName = NStr natName [108;111;114]`;;
let SOURCE_NAT_XOR_NAME = new_definition `source_natXorName = NStr natName [120;111;114]`;;
let SOURCE_NAT_SHIFTLEFT_NAME = new_definition `source_natShiftLeftName = NStr natName [115;104;105;102;116;76;101;102;116]`;;
let SOURCE_NAT_SHIFTRIGHT_NAME = new_definition `source_natShiftRightName = NStr natName [115;104;105;102;116;82;105;103;104;116]`;;
let SOURCE_BOOL_NAME = new_definition `source_boolName = NStr NAnon [66;111;111;108]`;;
let SOURCE_BOOL_TRUE_NAME = new_definition `source_boolTrueName = NStr source_boolName [116;114;117;101]`;;
let SOURCE_BOOL_FALSE_NAME = new_definition `source_boolFalseName = NStr source_boolName [102;97;108;115;101]`;;
let SOURCE_NAT_BINARY_NAMES = new_definition
 `source_natBinaryNames = [source_natAddName;source_natSubName;source_natMulName;source_natPowName;source_natBeqName;source_natBleName;
    natDivName;natModName;source_natGcdName;source_natLandName;source_natLorName;source_natXorName;source_natShiftLeftName;source_natShiftRightName]`;;
let SOURCE_NAT_WF_NAMES = new_definition
 `source_natWfNames = [natDivName;natModName;source_natGcdName;source_natLandName;source_natLorName;source_natXorName;source_natShiftLeftName;source_natShiftRightName]`;;
let SOURCE_NAT_OP_STORED = new_definition
 `source_natOpStored env c <=> match Env_find env c with SOME (CIDefn cv value hint) -> T | _ -> F`;;
let SOURCE_NAT_OP_RESULT = new_definition
 `source_natOpResult c a b =
    if c = source_natPredName then SOME (ELit (LitNat (a-1))) else
    if c = source_natAddName then SOME (ELit (LitNat (a+b))) else
    if c = source_natSubName then SOME (ELit (LitNat (a-b))) else
    if c = source_natMulName then SOME (ELit (LitNat (a*b))) else
    if c = source_natPowName then (if 16777216 < b then NONE else SOME (ELit (LitNat (a EXP b)))) else
    if c = natDivName then SOME (ELit (LitNat (a DIV b))) else
    if c = natModName then SOME (ELit (LitNat (a MOD b))) else
    if c = source_natGcdName then SOME (ELit (LitNat (source_natGcd a b))) else
    if c = source_natLandName then SOME (ELit (LitNat (source_natLand a b))) else
    if c = source_natLorName then SOME (ELit (LitNat (source_natLor a b))) else
    if c = source_natXorName then SOME (ELit (LitNat (source_natLxor a b))) else
    if c = source_natShiftLeftName then SOME (ELit (LitNat (a * 2 EXP b))) else
    if c = source_natShiftRightName then SOME (ELit (LitNat (a DIV 2 EXP b))) else
    if c = source_natBeqName then SOME (EConst (if a=b then source_boolTrueName else source_boolFalseName) []) else
    if c = source_natBleName then SOME (EConst (if a<=b then source_boolTrueName else source_boolFalseName) []) else NONE`;;
let SOURCE_REDUCE_NAT = new_definition
 `source_reduceNat r env depth e = match e with
    EApp (EConst c []) a -> if c = natSuccName /\ source_natLitSupported env then
      source_bind (source_call_whnf r env depth a) (\a'. match source_rawNatLit a' with
        SOME n -> INR (SOME (ELit (LitNat (n+1)))) | NONE -> INR NONE) else INR NONE
    | EApp (EApp (EConst c []) a) b -> if MEM c source_natBinaryNames /\ source_natOpStored env c then
      source_bind (source_call_whnf r env depth a) (\a'. match source_rawNatLit a' with
        SOME n1 -> source_bind (source_call_whnf r env depth b) (\b'. match source_rawNatLit b' with
          SOME n2 -> INR (source_natOpResult c n1 n2) | NONE -> INR NONE) | NONE -> INR NONE)
      else if MEM c source_natWfNames /\ source_natLitSupported env then
        source_bind (source_call_whnf r env depth a) (\a'. match source_rawNatLit a' with
          SOME n1 -> source_bind (source_call_whnf r env depth b) (\b'. match source_rawNatLit b' with
            SOME n2 -> source_fail SourceUnsupported SourceNativeNatUnsupported | NONE -> INR NONE) | NONE -> INR NONE)
      else INR NONE
    | _ -> INR NONE`;;
let SOURCE_NATIVE_SUCC_LITERAL = prove
 (`!r env d a a' n. source_natLitSupported env /\ source_call_whnf r env d a = INR a' /\ source_rawNatLit a' = SOME n ==>
    source_reduceNat r env d (EApp (EConst natSuccName []) a) = INR (SOME (ELit (LitNat (n+1))))`,
  SIMP_TAC[SOURCE_REDUCE_NAT; SOURCE_BIND_INR]);;
let SOURCE_NATIVE_FIRST_STUCK = prove
 (`!r env d c a b a'. MEM c source_natBinaryNames /\ source_natOpStored env c /\
    source_call_whnf r env d a = INR a' /\ source_rawNatLit a' = NONE ==>
    source_reduceNat r env d (EApp (EApp (EConst c []) a) b) = INR NONE`,
  SIMP_TAC[SOURCE_REDUCE_NAT; SOURCE_BIND_INR]);;
let SOURCE_NATIVE_BINARY_LITERALS = prove
 (`!r env d c a b a' b' n1 n2. MEM c source_natBinaryNames /\ source_natOpStored env c /\
    source_call_whnf r env d a = INR a' /\ source_rawNatLit a' = SOME n1 /\
    source_call_whnf r env d b = INR b' /\ source_rawNatLit b' = SOME n2 ==>
    source_reduceNat r env d (EApp (EApp (EConst c []) a) b) = INR (source_natOpResult c n1 n2)`,
  SIMP_TAC[SOURCE_REDUCE_NAT; SOURCE_BIND_INR]);;
let SOURCE_NATIVE_MISSING_CAPABILITY = prove
 (`!r env d c a b a' b' n1 n2. ~source_natOpStored env c /\ MEM c source_natWfNames /\ source_natLitSupported env /\
    source_call_whnf r env d a = INR a' /\ source_rawNatLit a' = SOME n1 /\
    source_call_whnf r env d b = INR b' /\ source_rawNatLit b' = SOME n2 ==>
    source_reduceNat r env d (EApp (EApp (EConst c []) a) b) = source_fail SourceUnsupported SourceNativeNatUnsupported`,
  SIMP_TAC[SOURCE_REDUCE_NAT; SOURCE_BIND_INR]);;
let source_native_name_rewrites = [SOURCE_NAT_PRED_NAME;SOURCE_NAT_ADD_NAME;SOURCE_NAT_SUB_NAME;SOURCE_NAT_MUL_NAME;
 SOURCE_NAT_POW_NAME;SOURCE_NAT_BEQ_NAME;SOURCE_NAT_BLE_NAME;SOURCE_NAT_GCD_NAME;SOURCE_NAT_LAND_NAME;SOURCE_NAT_LOR_NAME;
 SOURCE_NAT_XOR_NAME;SOURCE_NAT_SHIFTLEFT_NAME;SOURCE_NAT_SHIFTRIGHT_NAME;natDivName;natModName;natSuccName;
 injectivity "kname";injectivity "list";distinctness "kname";distinctness "list";ARITH_EQ];;
let SOURCE_NATIVE_PRED_NO_FAST_PATH = prove
 (`!r env d a. source_reduceNat r env d (EApp (EConst source_natPredName []) a) = INR NONE`,
  REWRITE_TAC(SOURCE_REDUCE_NAT::source_native_name_rewrites));;
let SOURCE_NATIVE_POW_LIMIT = prove
 (`!a b. 16777216 < b ==> source_natOpResult source_natPowName a b = NONE`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC(SOURCE_NAT_OP_RESULT::source_native_name_rewrites));;
let SOURCE_NATIVE_DIV_ZERO = prove
 (`!a. source_natOpResult natDivName a 0 = SOME (ELit (LitNat 0))`,
  REWRITE_TAC(SOURCE_NAT_OP_RESULT::DIV_ZERO::source_native_name_rewrites));;
let SOURCE_NATIVE_MOD_ZERO = prove
 (`!a. source_natOpResult natModName a 0 = SOME (ELit (LitNat a))`,
  REWRITE_TAC(SOURCE_NAT_OP_RESULT::MOD_ZERO::source_native_name_rewrites));;
let source_native_theorems = [
 "SOURCE_NATIVE_SUCC_LITERAL",SOURCE_NATIVE_SUCC_LITERAL;
 "SOURCE_NATIVE_FIRST_STUCK",SOURCE_NATIVE_FIRST_STUCK;
 "SOURCE_NATIVE_BINARY_LITERALS",SOURCE_NATIVE_BINARY_LITERALS;
 "SOURCE_NATIVE_MISSING_CAPABILITY",SOURCE_NATIVE_MISSING_CAPABILITY;
 "SOURCE_NATIVE_PRED_NO_FAST_PATH",SOURCE_NATIVE_PRED_NO_FAST_PATH;
 "SOURCE_NATIVE_POW_LIMIT",SOURCE_NATIVE_POW_LIMIT;
 "SOURCE_NATIVE_DIV_ZERO",SOURCE_NATIVE_DIV_ZERO;
 "SOURCE_NATIVE_MOD_ZERO",SOURCE_NATIVE_MOD_ZERO];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NATIVE VERIFIED] %s\n%!" name) source_native_theorems;;
