(* Exact retained metadata and values preserve the primitive interpretations. *)
open Con_leche;;
open Nat_iota;;
open Eq_iota_reduction;;
open Source_builtin_recursors;;
open Source_quot_reduction;;
open Source_resolution_reading;;
open Source_declaration_checks;;
let SOURCE_NAT_INTERPRETATION_RETAINED = prove
 (`!S env cval out next. NatInterpretation S env cval /\ source_retainedNames cval env next out ==>
   NatInterpretation S out next`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN
  MAP_EVERY (fun n -> MP_TAC(SPEC n(REWRITE_RULE[SOURCE_RETAINED_NAMES]
    (ASSUME `source_retainedNames cval env next out`))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"];STRIP_TAC])
   [`natName`;`natZeroName`;`natSuccName`;`natRecName`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_EQ_INTERPRETATION_RETAINED = prove
 (`!S env cval out next. EqInterpretation S env cval /\ source_retainedNames cval env next out ==>
   EqInterpretation S out next`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EQ_INTERPRETATION] THEN STRIP_TAC THEN
  MAP_EVERY (fun n -> MP_TAC(SPEC n(REWRITE_RULE[SOURCE_RETAINED_NAMES]
    (ASSUME `source_retainedNames cval env next out`))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"];STRIP_TAC])
   [`eqName`;`eqReflName`;`eqRecName`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_QUOT_INTERPRETATION_RETAINED = prove
 (`!S env cval out next. QuotInterpretation S env cval /\ source_retainedNames cval env next out ==>
   QuotInterpretation S out next`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QUOT_INTERPRETATION] THEN STRIP_TAC THEN
  MAP_EVERY (fun n -> MP_TAC(SPEC n(REWRITE_RULE[SOURCE_RETAINED_NAMES]
    (ASSUME `source_retainedNames cval env next out`))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"];STRIP_TAC])
   [`quotName`;`quotMkName`;`quotLiftName`;`quotIndName`;`quotSoundName`] THEN ASM_REWRITE_TAC[]);;
let source_primitive_interpretation_retained_theorems=["SOURCE_NAT_INTERPRETATION_RETAINED",SOURCE_NAT_INTERPRETATION_RETAINED;
"SOURCE_EQ_INTERPRETATION_RETAINED",SOURCE_EQ_INTERPRETATION_RETAINED;
"SOURCE_QUOT_INTERPRETATION_RETAINED",SOURCE_QUOT_INTERPRETATION_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PRIMITIVE INTERPRETATION RETAINED VERIFIED] %s\n%!" name)source_primitive_interpretation_retained_theorems;;
