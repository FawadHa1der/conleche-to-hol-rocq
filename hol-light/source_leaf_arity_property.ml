(* The field obligation needed by K53 is invariant under actual fresh
   telescope opening and closing outside the active restoration map. *)
open Con_leche;;
open Source_restored_abstract_arity;;
open Source_telescope_return_shape;;
let SOURCE_FIELD_LEAF_ARITY = new_definition
 `source_fieldLeafArity names n arity e <=>
   !us. source_nestOcc names 0 0 e /\ getAppFn(source_piResult e)=EConst n us ==>
    LENGTH(getAppArgs(source_piResult e))=arity`;;
let SOURCE_NAMED_OCC_FRESH_OPEN = prove
 (`!e names v A k. source_nestOcc names 0 0(source_inst1(EFVar v A)k e) <=>
   source_nestOcc names 0 0 e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_NEST_OCC;LT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_NEST_OCC;LT]) THEN ASM_MESON_TAC[]);;
let SOURCE_CONST_FRESH_OPEN_REFLECT = prove
 (`!e v A k n us. source_inst1(EFVar v A)k e=EConst n us ==> e=EConst n us`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INST1;distinctness "kexpr"] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "kexpr"]));;
let SOURCE_NAMED_PI_HEAD_OPEN_REVERSE = prove
 (`!e v A k n us. getAppFn(source_piResult(source_inst1(EFVar v A)k e))=EConst n us ==>
   getAppFn(source_piResult e)=EConst n us`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  POP_ASSUM MP_TAC THEN
  SIMP_TAC[SOURCE_PI_RESULT_NONPI;SOURCE_NONPI_OPEN;distinctness "kexpr"] THEN
  REWRITE_TAC[SOURCE_FVAR_INST_APP_HEAD] THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_PI_RESULT;getAppFn;distinctness "kexpr"] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PI_RESULT;getAppFn;distinctness "kexpr"]) THEN
  ASM_MESON_TAC[SOURCE_CONST_FRESH_OPEN_REFLECT]);;
let SOURCE_NAMED_OCC_RESTORED_ABSTRACT = prove
 (`!e f d k names. f d=NONE ==>
   (source_nestOcc names 0 0(source_replaceFVars f(source_abstract1 d k e)) <=>
    source_nestOcc names 0 0(source_replaceFVars f e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_SIMP_TAC[SOURCE_ABSTRACT1;SOURCE_REPLACE_FVARS;SOURCE_NEST_OCC;LT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_NEST_OCC;LT]));;
let SOURCE_FIELD_LEAF_ARITY_OPEN = prove
 (`!names n arity e v A k. source_fieldLeafArity names n arity e ==>
   source_fieldLeafArity names n arity(source_inst1(EFVar v A)k e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIELD_LEAF_ARITY;SOURCE_NAMED_OCC_FRESH_OPEN;SOURCE_PI_ARGS_OPEN] THEN
  MESON_TAC[SOURCE_NAMED_PI_HEAD_OPEN_REVERSE]);;
let SOURCE_FIELD_LEAF_ARITY_RESTORED_ABSTRACT = prove
 (`!names n arity e f d k. f d=NONE /\ source_fieldLeafArity names n arity(source_replaceFVars f e) ==>
   source_fieldLeafArity names n arity(source_replaceFVars f(source_abstract1 d k e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIELD_LEAF_ARITY] THEN STRIP_TAC THEN
  X_GEN_TAC `us:klevel list` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_RESTORED_ABSTRACT_PI_ARGS] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `us:klevel list` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAMED_OCC_RESTORED_ABSTRACT];
    MATCH_MP_TAC SOURCE_RESTORED_ABSTRACT_PI_HEAD_REVERSE THEN
    MAP_EVERY EXISTS_TAC[`d:num`;`k:num`] THEN ASM_REWRITE_TAC[]]);;
let source_leaf_arity_property_theorems=[
 "SOURCE_NAMED_OCC_FRESH_OPEN",SOURCE_NAMED_OCC_FRESH_OPEN;
 "SOURCE_CONST_FRESH_OPEN_REFLECT",SOURCE_CONST_FRESH_OPEN_REFLECT;
 "SOURCE_NAMED_PI_HEAD_OPEN_REVERSE",SOURCE_NAMED_PI_HEAD_OPEN_REVERSE;
 "SOURCE_NAMED_OCC_RESTORED_ABSTRACT",SOURCE_NAMED_OCC_RESTORED_ABSTRACT;
 "SOURCE_FIELD_LEAF_ARITY_OPEN",SOURCE_FIELD_LEAF_ARITY_OPEN;
 "SOURCE_FIELD_LEAF_ARITY_RESTORED_ABSTRACT",SOURCE_FIELD_LEAF_ARITY_RESTORED_ABSTRACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LEAF ARITY PROPERTY VERIFIED] %s\n%!" name)source_leaf_arity_property_theorems;;
