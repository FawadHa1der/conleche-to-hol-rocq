(* Exact operand normalization order for native Nat execution under shifting,
   including short circuiting before the second operand and failure results. *)
open Con_leche;;
open Source_native;;
open Source_shift_calls;;
open Source_shift_literal;;
let SOURCE_DEPTH_NATIVE_UNARY = prove
 (`!env r p d a. source_callsShift env r /\ p<=d /\ source_frame d a ==>
   source_bind(source_call_whnf r env(SUC d)(source_depthShift p a))(\w.
     match source_rawNatLit w with SOME n -> INR(SOME(ELit(LitNat(n+1)))) | NONE -> INR NONE)=
   source_depthMap(source_optionMap(source_depthShift p))
    (source_bind(source_call_whnf r env d a)(\w.
     match source_rawNatLit w with SOME n -> INR(SOME(ELit(LitNat(n+1)))) | NONE -> INR NONE))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN
  EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[SOURCE_DEPTH_RAW_NAT] THEN
  STRUCT_CASES_TAC(ISPEC `source_rawNatLit w`(cases "option")) THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP;SOURCE_DEPTH_SHIFT]);;
let SOURCE_DEPTH_NATIVE_BINARY = prove
 (`!env r p d a b. !finish:num->num->source_error+(kexpr option).
   source_callsShift env r /\ p<=d /\ source_frame d a /\ source_frame d b /\
   (!n m. finish n m=source_depthMap(source_optionMap(source_depthShift p))(finish n m)) ==>
   source_bind(source_call_whnf r env(SUC d)(source_depthShift p a))(\wa.
    match source_rawNatLit wa with SOME n ->
     source_bind(source_call_whnf r env(SUC d)(source_depthShift p b))(\wb.
      match source_rawNatLit wb with SOME m -> finish n m | NONE -> INR NONE)
     | NONE -> INR NONE)=
   source_depthMap(source_optionMap(source_depthShift p))
    (source_bind(source_call_whnf r env d a)(\wa.
     match source_rawNatLit wa with SOME n -> source_bind(source_call_whnf r env d b)(\wb.
      match source_rawNatLit wb with SOME m -> finish n m | NONE -> INR NONE)
     | NONE -> INR NONE))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN
  EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `wa:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[SOURCE_DEPTH_RAW_NAT] THEN
  STRUCT_CASES_TAC(ISPEC `source_rawNatLit wa`(cases "option")) THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `wb:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[SOURCE_DEPTH_RAW_NAT] THEN
  STRUCT_CASES_TAC(ISPEC `source_rawNatLit wb`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN ASM_MESON_TAC[]);;
let SOURCE_DEPTH_NATIVE_CONST = prove
 (`!env r p d c us a. source_callsShift env r /\ p<=d /\ source_frame d a ==>
   source_reduceNat r env(SUC d)(source_depthShift p(EApp(EConst c us)a))=
   source_depthMap(source_optionMap(source_depthShift p))(source_reduceNat r env d(EApp(EConst c us)a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `us:klevel list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_REDUCE_NAT;SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN
  MATCH_MP_TAC SOURCE_DEPTH_NATIVE_UNARY THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_NATIVE_BINARY_APP = prove
 (`!env r p d c us a b. source_callsShift env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_reduceNat r env(SUC d)(source_depthShift p(EApp(EApp(EConst c us)a)b))=
   source_depthMap(source_optionMap(source_depthShift p))(source_reduceNat r env d(EApp(EApp(EConst c us)a)b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `us:klevel list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_REDUCE_NAT;SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP]) THEN
  MATCH_MP_TAC SOURCE_DEPTH_NATIVE_BINARY THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_FAIL;SOURCE_DEPTH_NATIVE_RESULT]);;
let source_shift_native_calls_theorems = [
 "SOURCE_DEPTH_NATIVE_UNARY",SOURCE_DEPTH_NATIVE_UNARY;
 "SOURCE_DEPTH_NATIVE_BINARY",SOURCE_DEPTH_NATIVE_BINARY;
 "SOURCE_DEPTH_NATIVE_CONST",SOURCE_DEPTH_NATIVE_CONST;
 "SOURCE_DEPTH_NATIVE_BINARY_APP",SOURCE_DEPTH_NATIVE_BINARY_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT NATIVE CALLS VERIFIED] %s\n%!" name)source_shift_native_calls_theorems;;
