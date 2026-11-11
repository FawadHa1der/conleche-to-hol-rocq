(* Literal inspection and the exact source constructor expansions are fixed
   by fresh-depth renaming. Arithmetic output closure is already certified. *)
open Con_leche;;
open Source_literal_ops;;
open Source_literal_sound;;
open Source_native_sound;;
open Source_depth_shift;;
let SOURCE_DEPTH_RAW_NAT = prove
 (`!e p. source_rawNatLit(source_depthShift p e)=source_rawNatLit e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_RAW_NAT_LIT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_RAW_NAT_LIT]));;
let SOURCE_DEPTH_NAT_CTOR = prove
 (`!n p. source_depthShift p(natLitToConstructor n)=natLitToConstructor n`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN
  REWRITE_TAC[SOURCE_NAT_CTOR_CLOSED;LE_0]);;
let SOURCE_DEPTH_STR_CTOR = prove
 (`!s p. source_depthShift p(strLitToConstructor s)=strLitToConstructor s`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN
  REWRITE_TAC[SOURCE_STR_CTOR_CLOSED;LE_0]);;
let SOURCE_DEPTH_LIT_TO_CTOR = prove
 (`!env e p. source_litToCtorIfNat env(source_depthShift p e)=source_depthShift p(source_litToCtorIfNat env e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_LIT_TO_CTOR_IF_NAT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_LIT_TO_CTOR_IF_NAT] THEN NO_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `a:kliteral`(cases "kliteral")) THEN
  REWRITE_TAC[SOURCE_LIT_TO_CTOR_IF_NAT;SOURCE_DEPTH_SHIFT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_NAT_CTOR;SOURCE_DEPTH_SHIFT]);;
let SOURCE_DEPTH_NATIVE_RESULT = prove
 (`!c a b p. source_optionMap(source_depthShift p)(source_natOpResult c a b)=source_natOpResult c a b`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `out:kexpr` ASSUME_TAC)(ISPEC `source_natOpResult c a b`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;injectivity "option"] THEN MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN
  ASM_MESON_TAC[SOURCE_NATIVE_RESULT_CLOSED;LE_0]);;
let source_shift_literal_theorems = [
 "SOURCE_DEPTH_RAW_NAT",SOURCE_DEPTH_RAW_NAT;
 "SOURCE_DEPTH_NAT_CTOR",SOURCE_DEPTH_NAT_CTOR;
 "SOURCE_DEPTH_STR_CTOR",SOURCE_DEPTH_STR_CTOR;
 "SOURCE_DEPTH_LIT_TO_CTOR",SOURCE_DEPTH_LIT_TO_CTOR;
 "SOURCE_DEPTH_NATIVE_RESULT",SOURCE_DEPTH_NATIVE_RESULT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT LITERAL VERIFIED] %s\n%!" name)source_shift_literal_theorems;;
