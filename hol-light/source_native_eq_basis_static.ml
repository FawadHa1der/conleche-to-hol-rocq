(* The literal Eq basis supplies the complete stored constructor package.
   Its native carrier and reflexivity point remain the actual operations. *)
open Con_leche;;
open Source_native_eq_datum;;
open Source_native_eq_basis_record;;
open Source_native_eq_companions;;
open Source_native_eq_ctor_value;;
open Source_native_eq_return;;
open Source_native_eq_parameters;;
open Source_stored_positive_indices;;
open Source_basis_recursors;;
open Eq_iota_reduction;;
let SOURCE_NATIVE_EQ_POSITIVE_INDICES = prove
 (`!S cval env. source_lfpPositiveIndices(source_nativeEqDatum S cval env)`,
  REWRITE_TAC[SOURCE_LFP_POSITIVE_INDICES;SOURCE_NATIVE_EQ_DATUM_LEVEL;ARITH_EQ]);;
let SOURCE_NATIVE_EQ_BASIS_STATIC = prove
 (`!S cval env out. SetTheory S /\ source_checkBasis env BasisEq=INR out ==>
   source_lfpFormerRecord S(source_nativeEqDatum S cval env)out(source_basisReading BasisEq S cval) /\
   source_lfpConstructorDomains S(source_nativeEqDatum S cval env)out /\
   source_lfpTableShape(source_nativeEqDatum S cval env) /\
   source_lfpFieldBounds S(source_nativeEqDatum S cval env) /\
   source_lfpInjectionLaw S(source_nativeEqDatum S cval env) /\
   source_lfpPositiveIndices(source_nativeEqDatum S cval env) /\
   source_lfpCtorSyntax(source_nativeEqDatum S cval env)out /\
   source_lfpCtorResults(source_nativeEqDatum S cval env)out /\
   source_lfpCtorReturnGuards(source_nativeEqDatum S cval env)out /\
   source_lfpCtorReturnArities(source_nativeEqDatum S cval env)out /\
   source_lfpCtorValues S(source_nativeEqDatum S cval env)(source_basisReading BasisEq S cval)out /\
   source_lfpCtorParameters S(source_nativeEqDatum S cval env)(source_basisReading BasisEq S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`out:kenv`]
    SOURCE_NATIVE_EQ_BASIS_RECORD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `EqInterpretation S out(source_basisReading BasisEq S cval)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BASIS_OWN_EQ THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[EQ_INTERPRETATION]
    (ASSUME `EqInterpretation S out(source_basisReading BasisEq S cval)`)) THEN
  ASM_SIMP_TAC[SOURCE_NATIVE_EQ_TABLE_SHAPE;SOURCE_NATIVE_EQ_FIELD_BOUNDS;
   SOURCE_NATIVE_EQ_DATUM_INJECTION;SOURCE_NATIVE_EQ_POSITIVE_INDICES;
   SOURCE_NATIVE_EQ_CTOR_SYNTAX;SOURCE_NATIVE_EQ_CTOR_RESULTS;
   SOURCE_NATIVE_EQ_CTOR_RETURN_GUARDS;SOURCE_NATIVE_EQ_CTOR_RETURN_ARITIES;
   SOURCE_NATIVE_EQ_CTOR_VALUES;SOURCE_NATIVE_EQ_CTOR_PARAMETERS]);;
let source_native_eq_basis_static_theorems=[
 "SOURCE_NATIVE_EQ_POSITIVE_INDICES",SOURCE_NATIVE_EQ_POSITIVE_INDICES;
 "SOURCE_NATIVE_EQ_BASIS_STATIC",SOURCE_NATIVE_EQ_BASIS_STATIC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ BASIS STATIC VERIFIED] %s\n%!" name)source_native_eq_basis_static_theorems;;
