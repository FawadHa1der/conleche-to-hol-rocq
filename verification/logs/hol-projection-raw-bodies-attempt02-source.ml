(* Exact raw-telescope correspondence for the actual lifted substitution
   loop. No membership assumption is imposed on substituted field values. *)
open Con_leche;;
open Source_syntax;;
open Source_block_shape;;
open Source_projection_syntax;;
open Source_projection_substitution_chain;;
let SOURCE_PROJECTION_INST_FIELDS = new_recursive_definition list_RECURSION
 `(!v k. source_projectionInstFields v k []=[]) /\
  (!dom fs v k. source_projectionInstFields v k(CONS dom fs)=
   CONS(source_instantiate1Lift dom v k)(source_projectionInstFields v(SUC k)fs))`;;
let SOURCE_PROJECTION_INST_FIELDS_LENGTH = prove
 (`!fs v k. LENGTH(source_projectionInstFields v k fs)=LENGTH fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_PROJECTION_INST_FIELDS;LENGTH]);;
let SOURCE_PROJECTION_INSTANTIATE_MK_PIS = prove
 (`!fs v k body. source_instantiate1Lift(source_mkPis fs body)v k=
   source_mkPis(source_projectionInstFields v k fs)(source_instantiate1Lift body v(k+LENGTH fs))`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_INSTANTIATE1_LIFT;
    SOURCE_PROJECTION_INST_FIELDS;LENGTH;ADD_CLAUSES]);;
let SOURCE_INST_PIS_AT_LIFT_MK_PIS = prove
 (`!args fs body. LENGTH(fs:kexpr list)=LENGTH(args:kexpr list) ==>
   source_instPisAtLift args(source_mkPis fs body)=SOME(source_projectionArgsLift args 0 body)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;LENGTH_EQ_NIL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SOURCE_MK_PIS;SOURCE_INST_PIS_AT_LIFT;SOURCE_PROJECTION_ARGS_LIFT];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "raw_prefix_ih") THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `fs:kexpr list`(cases "list")) THENL
   [REWRITE_TAC[LENGTH;NOT_SUC];ALL_TAC] THEN
  REWRITE_TAC[LENGTH;SUC_INJ] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_MK_PIS;SOURCE_INST_PIS_AT_LIFT;SOURCE_PROJECTION_INSTANTIATE_MK_PIS;
    SOURCE_PROJECTION_ARGS_LIFT;ADD_CLAUSES] THEN
  USE_THEN "raw_prefix_ih" (MP_TAC o SPECL[
    `source_projectionInstFields(h:kexpr)0(a1:kexpr list)`;
    `source_instantiate1Lift body h(LENGTH(t:kexpr list))`]) THEN
  ASM_REWRITE_TAC[SOURCE_PROJECTION_INST_FIELDS_LENGTH] THEN
  (fun goal -> print_endline "RAW_PREFIX_RESIDUAL"; print_goal goal; ALL_TAC goal));;
let SOURCE_INST_PIS_AT_LIFT_RAW_TAIL = prove
 (`!args e fs body. source_stripPis(LENGTH args)e=SOME(fs,body) ==>
   source_instPisAtLift args e=SOME(source_projectionArgsLift args 0 body)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`LENGTH(args:kexpr list)`;`e:kexpr`;`fs:kexpr list`;`body:kexpr`]
    SOURCE_STRIP_PIS_REBUILD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis(fs:kexpr list)body=e`)] THEN
  MATCH_MP_TAC SOURCE_INST_PIS_AT_LIFT_MK_PIS THEN ASM_REWRITE_TAC[]);;
let source_projection_raw_bodies_theorems=[
 "SOURCE_PROJECTION_INST_FIELDS_LENGTH",SOURCE_PROJECTION_INST_FIELDS_LENGTH;
 "SOURCE_PROJECTION_INSTANTIATE_MK_PIS",SOURCE_PROJECTION_INSTANTIATE_MK_PIS;
 "SOURCE_INST_PIS_AT_LIFT_MK_PIS",SOURCE_INST_PIS_AT_LIFT_MK_PIS;
 "SOURCE_INST_PIS_AT_LIFT_RAW_TAIL",SOURCE_INST_PIS_AT_LIFT_RAW_TAIL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION RAW BODIES VERIFIED] %s\n%!" name)source_projection_raw_bodies_theorems;;
