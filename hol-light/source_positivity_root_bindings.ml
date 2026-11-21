(* Closed accepted root constructor declarations and the actual initial
   block bindings discharge the starting judgment of the node induction. *)
open Con_leche;;
open Source_positivity_binding_induction;;
open Source_positivity_binding_goal;;
open Source_positivity_stack_variables;;
open Source_positivity_node_structure;;
open Source_positivity_tree;;
open Source_crest_bindings;;
let SOURCE_POS_ROOT_CTOR_BINDINGS = prove
 (`!S cval env phi r ctx holes cs ts.
   source_callsSound S cval env phi r /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\ LENGTH holes=LENGTH(source_ctxNames ctx) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0)cs /\
   source_posInstDeriv r env ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
     (source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts ==>
   ALL(source_posNodeBindings ctx(APPEND(source_ctxParams ctx)holes))(source_posForest ts)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs`;
   `ts:source_pos_tree list`]SOURCE_POS_INST_DERIV_BINDINGS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`APPEND(source_ctxParams ctx)holes`]) THEN
  ASM_REWRITE_TAC[SOURCE_POS_BINDING_J;SOURCE_POS_STACK_VARIABLES_NIL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`;`crest:kexpr`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=0 /\
    source_bvarBound(source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=0` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN ASM_MESON_TAC[ALL_MEM;FST];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv)`;`crest:kexpr`]SOURCE_CREST_FRAME) THEN
    ASM_REWRITE_TAC[LE_0];
    MATCH_MP_TAC SOURCE_CREST_KNOWN THEN MAP_EVERY EXISTS_TAC
     [`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv)`] THEN
    ASM_REWRITE_TAC[LE_0] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_SELF]]);;
let SOURCE_POS_ROOT_FOREST_BINDINGS = prove
 (`!css S cval env phi r ctx holes forests.
   source_callsSound S cval env phi r /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\ LENGTH holes=LENGTH(source_ctxNames ctx) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   ALL(ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0))css /\
   ALL2(\cs ts. source_posInstDeriv r env ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
     (source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests ==>
   ALL(source_posNodeBindings ctx(APPEND(source_ctxParams ctx)holes))(source_posForest(source_flat forests))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `forests:(source_pos_tree list)list`(cases "list")) THEN
    REWRITE_TAC[ALL2;SOURCE_FLAT;SOURCE_POS_NODES;ALL] THEN MESON_TAC[];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `forests:(source_pos_tree list)list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `ts:source_pos_tree list`(X_CHOOSE_THEN `tss:(source_pos_tree list)list` SUBST1_TAC))) THEN
  REWRITE_TAC[ALL2;ALL;SOURCE_FLAT;SOURCE_POS_FOREST_APPEND;ALL_APPEND] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_POS_ROOT_CTOR_BINDINGS];
   REMOVE_THEN "IH"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`holes:kexpr list`;`tss:(source_pos_tree list)list`]) THEN
   ASM_REWRITE_TAC[]]);;
let source_positivity_root_bindings_theorems=[
 "SOURCE_POS_ROOT_CTOR_BINDINGS",SOURCE_POS_ROOT_CTOR_BINDINGS;
 "SOURCE_POS_ROOT_FOREST_BINDINGS",SOURCE_POS_ROOT_FOREST_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT BINDINGS VERIFIED] %s\n%!" name)source_positivity_root_bindings_theorems;;
