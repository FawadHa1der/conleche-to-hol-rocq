(* The actual projection-body loop traverses a typed constructor telescope
   using the projected values themselves. This is the nonpoint spine case;
   erased carriers require the source's separate field-sort guard argument. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_block_shape;;
open Source_defeq_body;;
open Source_projection_syntax;;
open Source_projection_telescope_step;;
let SOURCE_PROJECTION_SPINE_VALUES = new_recursive_definition num_RECURSION
 `(!S i major. source_projectionSpineValues S i 0 major=[]) /\
  (!n S i major. source_projectionSpineValues S i(SUC n)major=
    CONS(st_field S(SUC i)major)(source_projectionSpineValues S(SUC i)n major))`;;
let SOURCE_PROJ_BODIES_GO_STEP = prove
 (`!t n i e bodies. source_structProjBodiesGo t(SUC n)i e=SOME bodies <=>
   ?dom body tail. e=EForall dom body /\
    source_structProjBodiesGo t n(SUC i)(source_instantiate1Lift body(source_structProjArgP t i)0)=SOME tail /\
    bodies=CONS dom tail`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_STRUCT_PROJ_BODIES_GO;SOURCE_OPTION_MAP_SOME;
    distinctness "kexpr";injectivity "kexpr";distinctness "option"] THEN MESON_TAC[]);;
let SOURCE_PROJ_BODIES_GO_TYPED = prove
 (`!n t i e bodies S cval env phi rho f.
   SetTheory S /\ source_structProjBodiesGo t n i e=SOME bodies /\
   ~source_hasFvar e /\ GradedDenoted S cval env e phi rho /\
   st_mem S f(interp S cval env e phi rho) /\
   spine_slots S f(source_projectionSpineValues S i n(rho 0)) /\
   ~(spine_apps S f(source_projectionSpineValues S i n(rho 0))=st_pt S) /\
   (!j. j<n ==> ?entry. Env_findProj env t(i+j)=SOME entry) ==>
   ALL2(\body field. GradedDenoted S cval env body phi rho /\
     st_IsTy S(interp S cval env body phi rho) /\
     st_mem S field(interp S cval env body phi rho))
    bodies(source_projectionSpineValues S i n(rho 0))`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_PROJ_BODIES_GO;injectivity "option"] THEN
    STRIP_TAC THEN UNDISCH_TAC `([]:kexpr list)=bodies` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_PROJECTION_SPINE_VALUES;ALL2];
    POP_ASSUM(LABEL_TAC "body_ih") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `?dom body tail. e=EForall dom body /\
      source_structProjBodiesGo t n(SUC i)(source_instantiate1Lift body(source_structProjArgP t i)0)=SOME tail /\
      bodies=CONS dom tail`
     (X_CHOOSE_THEN `dom:kexpr`(X_CHOOSE_THEN `body:kexpr`
       (X_CHOOSE_THEN `tail:kexpr list` STRIP_ASSUME_TAC))) THENL
     [ASM_MESON_TAC[SOURCE_PROJ_BODIES_GO_STEP];ALL_TAC] THEN
    SUBGOAL_THEN `?entry. Env_findProj env t i=SOME entry` ASSUME_TAC THENL
     [MP_TAC(SPEC `0`(ASSUME
       `!j. j<SUC n ==> ?entry. Env_findProj env t(i+j)=SOME entry`)) THEN
      REWRITE_TAC[LT_0;ADD_CLAUSES];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `rho:num->V`;`t:kname`;`i:num`]SOURCE_STRUCT_PROJECTION_ARGUMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~source_hasFvar body` ASSUME_TAC THENL
     [UNDISCH_TAC `~source_hasFvar e` THEN ASM_REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `rho:num->V`;`dom:kexpr`;`body:kexpr`;`source_structProjArgP t i`;`f:V`;
      `source_projectionSpineValues S(SUC i)n(rho 0)`]SOURCE_PROJECTION_TYPED_SPINE_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SOURCE_PROJECTION_SPINE_VALUES];ALL_TAC] THEN
    STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `interp S cval env(source_structProjArgP t i)phi rho=st_field S(SUC i)(rho 0)`]) THEN
    REWRITE_TAC[ASSUME `(bodies:kexpr list)=CONS dom tail`;SOURCE_PROJECTION_SPINE_VALUES;ALL2] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `GradedDenoted S cval env e phi rho` THEN
      ASM_REWRITE_TAC[GradedDenoted] THEN ASM_MESON_TAC[];
      USE_THEN "body_ih" (fun th->MATCH_MP_TAC(SPECL[`t:kname`;`SUC i`;
        `source_instantiate1Lift body(source_structProjArgP t i)0`;`tail:kexpr list`;
        `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
        `st_app S f(st_field S(SUC i)(rho 0))`]th)) THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `SUC j<SUC n` ASSUME_TAC THENL [ASM_REWRITE_TAC[LT_SUC];ALL_TAC] THEN
      SUBGOAL_THEN `SUC i+j=i+SUC j` SUBST1_TAC THENL [REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
      MATCH_ACCEPT_TAC(MP(SPEC `SUC j`(ASSUME
       `!j. j<SUC n ==> ?entry. Env_findProj env t(i+j)=SOME entry`))
       (ASSUME `SUC j<SUC n`))]]);;
let source_projection_body_traversal_theorems=[
 "SOURCE_PROJ_BODIES_GO_STEP",SOURCE_PROJ_BODIES_GO_STEP;
 "SOURCE_PROJ_BODIES_GO_TYPED",SOURCE_PROJ_BODIES_GO_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION BODY TRAVERSAL VERIFIED] %s\n%!" name)source_projection_body_traversal_theorems;;
