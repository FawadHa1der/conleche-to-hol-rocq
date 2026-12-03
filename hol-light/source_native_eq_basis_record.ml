(* Successful installation of the original Eq basis creates its exact
   native datum, with both the semantic former and real constructor domain. *)
open Con_leche;;
open Source_native_eq_datum;;
open Source_native_eq_former_record;;
open Source_native_eq_ctor_domain;;
open Source_basis_recursors;;
open Source_basis_native;;
open Source_history_basis_records;;
open Eq_install;;
open Eq_iota_reduction;;
let SOURCE_NATIVE_EQ_BASIS_RECORD = prove
 (`!S cval env out. SetTheory S /\ source_checkBasis env BasisEq=INR out ==>
   source_lfpFormerRecord S(source_nativeEqDatum S cval env)out(source_basisReading BasisEq S cval) /\
   source_lfpConstructorDomains S(source_nativeEqDatum S cval env)out /\
   source_retainedNames cval env(source_basisReading BasisEq S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `EqInterpretation S out(source_basisReading BasisEq S cval)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BASIS_OWN_EQ THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NATIVE_EQ_FORMER_RECORD THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[EQ_INTERPRETATION];
      ASM_MESON_TAC[EQ_INTERPRETATION;E_EQVAL_CORE];
      MATCH_MP_TAC SOURCE_BASIS_TRANSFER THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SOURCE_NATIVE_EQ_CONSTRUCTOR_DOMAINS THEN ASM_MESON_TAC[EQ_INTERPRETATION];
    MATCH_MP_TAC SOURCE_BASIS_RETAINED_NAMES THEN ASM_REWRITE_TAC[]]);;
let source_native_eq_basis_record_theorems=["SOURCE_NATIVE_EQ_BASIS_RECORD",SOURCE_NATIVE_EQ_BASIS_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ BASIS RECORD VERIFIED] %s\n%!" name)source_native_eq_basis_record_theorems;;
