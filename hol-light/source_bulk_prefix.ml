(* The replacement valuation at depth zero is the ordinary semantic prefix
   used by dependent stored projection bodies. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_list_inst;;
open Source_bulk_syntax;;
open Source_bulk_reading;;
open Source_bulk_grading;;
let SOURCE_VALUE_PREFIX = new_recursive_definition list_RECURSION
 `(!rho. source_valuePrefix [] rho=rho) /\
  (!x xs rho. source_valuePrefix(CONS x xs)rho=vpush x(source_valuePrefix xs rho))`;;
let SOURCE_BULK_PREFIX = prove
 (`!vs S cval env phi d rho i. source_bulkRho S cval env phi vs d 0 rho i=
   source_valuePrefix(MAP(\v. interp S cval env(source_readAt d v)phi rho)vs)rho i`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BULK_RHO_ZERO;MAP;SOURCE_VALUE_PREFIX;LENGTH;LT;SUB_0];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BULK_RHO_ZERO]) THEN
  ASM_REWRITE_TAC[SOURCE_BULK_RHO_ZERO;MAP;SOURCE_VALUE_PREFIX;SOURCE_NTH;LENGTH;
    vpush;LT_0;LT_SUC;NOT_SUC;SUC_SUB1;SUB_SUC]);;
let SOURCE_BULK_PREFIX_FUN = prove
 (`!vs S cval env phi d rho. source_bulkRho S cval env phi vs d 0 rho=
   source_valuePrefix(MAP(\v. interp S cval env(source_readAt d v)phi rho)vs)rho`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_BULK_PREFIX]);;
let SOURCE_BULK_PREFIX_READING = prove
 (`!e S cval env phi vs d rho. source_fvarRange e=0 /\ ALL(\v. source_bvarBound v=0)vs ==>
   interp S cval env(source_readAt d(source_instantiateList vs e 0))phi rho=
   interp S cval env e phi(source_valuePrefix(MAP(\v. interp S cval env(source_readAt d v)phi rho)vs)rho)`,
  SIMP_TAC[SOURCE_BULK_READING_ZERO;SOURCE_BULK_PREFIX_FUN]);;
let SOURCE_BULK_PREFIX_GRADING = prove
 (`!e S cval env phi vs d rho. source_fvarRange e=0 /\ ALL(\v. source_bvarBound v=0)vs /\
   ALL(\v. GradedDenoted S cval env(source_readAt d v)phi rho)vs ==>
   (GradedDenoted S cval env(source_readAt d(source_instantiateList vs e 0))phi rho <=>
    GradedDenoted S cval env e phi(source_valuePrefix(MAP(\v. interp S cval env(source_readAt d v)phi rho)vs)rho))`,
  SIMP_TAC[SOURCE_BULK_GRADING_ZERO;SOURCE_BULK_PREFIX_FUN]);;
let source_bulk_prefix_theorems = [
 "SOURCE_BULK_PREFIX",SOURCE_BULK_PREFIX;
 "SOURCE_BULK_PREFIX_FUN",SOURCE_BULK_PREFIX_FUN;
 "SOURCE_BULK_PREFIX_READING",SOURCE_BULK_PREFIX_READING;
 "SOURCE_BULK_PREFIX_GRADING",SOURCE_BULK_PREFIX_GRADING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BULK PREFIX VERIFIED] %s\n%!" name)source_bulk_prefix_theorems;;
