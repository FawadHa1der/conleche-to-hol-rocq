(* An actual generated field body is obtained by the source's own prefix
   substitution loop, with parameters followed by earlier projections. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_projection_syntax;;
open Source_projection_telescope_step;;
open Source_projection_body_traversal;;
open Source_projection_parameter_traversal;;
let SOURCE_PROJECTION_ARGUMENTS = new_recursive_definition num_RECURSION
 `(!t i. source_projectionArguments t i 0=[]) /\
  (!n t i. source_projectionArguments t i(SUC n)=
   CONS(source_structProjArgP t i)(source_projectionArguments t(SUC i)n))`;;
let SOURCE_PROJECTION_ARGUMENTS_LENGTH = prove
 (`!n t i. LENGTH(source_projectionArguments t i n)=n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_PROJECTION_ARGUMENTS;LENGTH]);;
let SOURCE_INST_PIS_AT_LIFT_APPEND = prove
 (`!args rest e. source_instPisAtLift(APPEND args rest)e=
   source_optionBind(source_instPisAtLift args e)(source_instPisAtLift rest)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND;SOURCE_INST_PIS_AT_LIFT;SOURCE_OPTION_BIND];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[APPEND;SOURCE_INST_PIS_AT_LIFT;SOURCE_OPTION_BIND]);;
let projection_prefix_debug name : tactic = fun goal -> print_endline name; print_goal goal; ALL_TAC goal;;
let SOURCE_PROJ_BODIES_GO_PREFIX = prove
 (`!n t i e bodies j. source_structProjBodiesGo t n i e=SOME bodies /\ j<n ==>
   ?tail. source_instPisAtLift(source_projectionArguments t i j)e=SOME(EForall(EL j bodies)tail)`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "projection_prefix_ih") THEN
  MAP_EVERY X_GEN_TAC[`t:kname`;`i:num`;`e:kexpr`;`bodies:kexpr list`] THEN
  INDUCT_TAC THENL
   [projection_prefix_debug "PREFIX_ZERO" THEN REWRITE_TAC[LT_0] THEN projection_prefix_debug "PREFIX_ZERO_REWRITE" THEN DISCH_TAC THEN
    MP_TAC(SPECL[`t:kname`;`n:num`;`i:num`;`e:kexpr`;`bodies:kexpr list`]SOURCE_PROJ_BODIES_GO_STEP) THEN
    ASM_REWRITE_TAC[] THEN projection_prefix_debug "PREFIX_EXTRACT" THEN DISCH_THEN(X_CHOOSE_THEN `dom:kexpr`(X_CHOOSE_THEN `body:kexpr`
      (X_CHOOSE_THEN `tail:kexpr list` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[SOURCE_PROJECTION_ARGUMENTS;SOURCE_INST_PIS_AT_LIFT;EL;HD];
    projection_prefix_debug "PREFIX_SUCCESSOR" THEN REWRITE_TAC[LT_SUC] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`t:kname`;`n:num`;`i:num`;`e:kexpr`;`bodies:kexpr list`]SOURCE_PROJ_BODIES_GO_STEP) THEN
    ASM_REWRITE_TAC[] THEN projection_prefix_debug "PREFIX_EXTRACT" THEN DISCH_THEN(X_CHOOSE_THEN `dom:kexpr`(X_CHOOSE_THEN `body:kexpr`
      (X_CHOOSE_THEN `tail:kexpr list` STRIP_ASSUME_TAC))) THEN
    projection_prefix_debug "PREFIX_BEFORE_IH" THEN USE_THEN "projection_prefix_ih" (MP_TAC o SPECL[`t:kname`;`SUC i`;
      `source_instantiate1Lift body(source_structProjArgP t i)0`;`tail:kexpr list`;`j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `rawtail:kexpr` ASSUME_TAC) THEN
    EXISTS_TAC `rawtail:kexpr` THEN
    ASM_REWRITE_TAC[SOURCE_PROJECTION_ARGUMENTS;SOURCE_INST_PIS_AT_LIFT;EL;TL]]);;
let SOURCE_STRUCT_PROJ_BODIES_PREFIX = prove
 (`!t np nf cty bodies j. source_structProjBodies t np nf cty=SOME bodies /\ j<nf ==>
   ?tail. source_instPisAtLift(APPEND(source_structProjPs np)(source_projectionArguments t 0 j))cty=
     SOME(EForall(EL j bodies)tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_PROJ_BODIES;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `mid:kexpr` STRIP_ASSUME_TAC)ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_INST_PIS_AT_LIFT_APPEND;SOURCE_OPTION_BIND] THEN
  MATCH_MP_TAC SOURCE_PROJ_BODIES_GO_PREFIX THEN EXISTS_TAC `nf:num` THEN ASM_REWRITE_TAC[]);;
let SOURCE_PROJECTION_ARGUMENTS_VALUES = prove
 (`!n t i S cval env phi rho.
   (!j. j<n ==> ?entry. Env_findProj env t(i+j)=SOME entry) ==>
   MAP(\a. interp S cval env a phi rho)(source_projectionArguments t i n)=
     source_projectionSpineValues S i n(rho 0) /\
   ALL(\a. ~source_hasFvar a /\ GradedDenoted S cval env a phi rho)(source_projectionArguments t i n)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_PROJECTION_ARGUMENTS;SOURCE_PROJECTION_SPINE_VALUES;MAP;ALL];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "projection_values_ih") THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?entry. Env_findProj env t i=SOME entry` ASSUME_TAC THENL
   [MP_TAC(SPEC `0`(ASSUME `!j. j<SUC n ==> ?entry. Env_findProj env t(i+j)=SOME entry`)) THEN
    REWRITE_TAC[ADD_CLAUSES;LT_0];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `t:kname`;`i:num`]SOURCE_STRUCT_PROJECTION_ARGUMENT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "projection_values_ih" (MP_TAC o SPECL[`t:kname`;`SUC i`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `SUC j`(ASSUME `!j. j<SUC n ==> ?entry. Env_findProj env t(i+j)=SOME entry`)) THEN
    ASM_REWRITE_TAC[LT_SUC;ADD_CLAUSES];ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_PROJECTION_ARGUMENTS;SOURCE_PROJECTION_SPINE_VALUES;MAP;ALL]);;
let source_projection_generator_prefix_theorems=[
 "SOURCE_PROJECTION_ARGUMENTS_LENGTH",SOURCE_PROJECTION_ARGUMENTS_LENGTH;
 "SOURCE_INST_PIS_AT_LIFT_APPEND",SOURCE_INST_PIS_AT_LIFT_APPEND;
 "SOURCE_PROJ_BODIES_GO_PREFIX",SOURCE_PROJ_BODIES_GO_PREFIX;
 "SOURCE_STRUCT_PROJ_BODIES_PREFIX",SOURCE_STRUCT_PROJ_BODIES_PREFIX;
 "SOURCE_PROJECTION_ARGUMENTS_VALUES",SOURCE_PROJECTION_ARGUMENTS_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION GENERATOR PREFIX VERIFIED] %s\n%!" name)source_projection_generator_prefix_theorems;;
