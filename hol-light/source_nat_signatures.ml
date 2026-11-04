(* Stored source operation pins derive the dispatcher's signature service. *)
open Con_leche;;
open Graded_kernel;;
open Source_syntax;;
open Source_claims;;
open Source_literal_sound;;
open Source_stuck_sound;;
open Source_native;;
open Source_native_sound;;
open Source_nat_pins;;
let SOURCE_NAT_PINNED_TYPE = new_definition
 `source_natPinnedType c=if c=source_natPredName then EForall(EConst natName [])(EConst natName [])
   else EForall(EConst natName [])(EForall(EConst natName [])(source_nativeBinaryCod c))`;;
let SOURCE_NAT_COD_PIN = prove
 (`!env c e. source_natOpCod env c e ==> e=source_nativeBinaryCod c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_OP_COD; SOURCE_NATIVE_BINARY_COD] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_NAT_PRED_COD = prove
 (`source_nativeBinaryCod source_natPredName=EConst natName []`,
  REWRITE_TAC(SOURCE_NATIVE_BINARY_COD::source_native_name_rewrites));;
let SOURCE_NAT_TYPE_PIN_EXACT = prove
 (`!env c ty. source_natOpTyPinned env c ty ==> ty=source_natPinnedType c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_OP_TYPE_PIN; SOURCE_NAT_PINNED_TYPE] THEN COND_CASES_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN REWRITE_TAC[] THEN
  REPEAT(source_stuck_match_case_tac THEN REWRITE_TAC[]) THENL
   [ASM_MESON_TAC[SOURCE_NAT_COD_PIN; SOURCE_NAT_PRED_COD];
    STRUCT_CASES_TAC(ISPEC `a1:kexpr` (cases "kexpr")) THEN REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NAT_COD_PIN]]);;
let SOURCE_NAT_PINNED_DECL = prove
 (`!env c. source_natOpStoredOk env c ==> source_monoDecl env c (source_natPinnedType c)`,
  REWRITE_TAC[SOURCE_NAT_STORED_OK_EXACT; SOURCE_MONO_DECL] THEN MESON_TAC[SOURCE_NAT_TYPE_PIN_EXACT; toConstantVal]);;
let SOURCE_NAT_BINARY_NOT_PRED = prove
 (`!c. MEM c source_natBinaryNames ==> ~(c=source_natPredName)`,
  REWRITE_TAC[SOURCE_NAT_BINARY_NAMES; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC source_native_name_rewrites);;
let SOURCE_NAT_SIGNATURE = prove
 (`!S cval env phi c d. SetTheory S /\ GradedEnvModel S env cval /\ MEM c source_natBinaryNames /\
   source_natOpGuard env c /\ source_natOpStoredOk env c ==>
   source_natLitSupported env /\ source_fullClaim S cval env phi d (EConst c [])
     (EForall(EConst natName [])(EForall(EConst natName [])(source_nativeBinaryCod c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_GUARD_LITERAL]; ALL_TAC] THEN
  SUBGOAL_THEN `source_monoDecl env c (EForall(EConst natName [])(EForall(EConst natName [])(source_nativeBinaryCod c)))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_PINNED_DECL; SOURCE_NAT_PINNED_TYPE; SOURCE_NAT_BINARY_NOT_PRED]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NATIVE_BINARY_COD]) THEN
  MATCH_MP_TAC SOURCE_CLOSED_GINFER_FULL THEN REWRITE_TAC[SOURCE_NATIVE_BINARY_COD; SOURCE_FVARRANGE; SOURCE_BVARBOUND; MAX; LE_REFL; PRE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[SOURCE_NATIVE_BINARY_COD; instL; MAP]);;
let SOURCE_NAT_SIGNATURES_FROM_PINS = prove
 (`!S cval env. SetTheory S /\ GradedEnvModel S env cval /\
   (!c. MEM c source_natBinaryNames /\ source_natOpStored env c ==> source_natOpGuard env c /\ source_natOpStoredOk env c) ==>
   !phi. source_nativeSignatures S cval env phi`,
  REWRITE_TAC[SOURCE_NATIVE_SIGNATURES] THEN MESON_TAC[SOURCE_NAT_SIGNATURE]);;
let source_nat_signatures_theorems = [
 "SOURCE_NAT_COD_PIN",SOURCE_NAT_COD_PIN;
 "SOURCE_NAT_PRED_COD",SOURCE_NAT_PRED_COD;
 "SOURCE_NAT_TYPE_PIN_EXACT",SOURCE_NAT_TYPE_PIN_EXACT;
 "SOURCE_NAT_PINNED_DECL",SOURCE_NAT_PINNED_DECL;
 "SOURCE_NAT_BINARY_NOT_PRED",SOURCE_NAT_BINARY_NOT_PRED;
 "SOURCE_NAT_SIGNATURE",SOURCE_NAT_SIGNATURE;
 "SOURCE_NAT_SIGNATURES_FROM_PINS",SOURCE_NAT_SIGNATURES_FROM_PINS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT SIGNATURES VERIFIED] %s\n%!" name) source_nat_signatures_theorems;;
