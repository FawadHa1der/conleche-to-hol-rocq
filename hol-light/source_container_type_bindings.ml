(* Executed stored-former instantiation and mutual-group growth preserve
   exact source binding provenance of arbitrary parameter expressions. *)
open Con_leche;;
open Source_container_type_frames;;
open Source_hole_binding_scope;;
let SOURCE_NEST_INST_TYPE_BINDINGS = prove
 (`!ctx env hi key ni ty vars. source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)(source_keyArgs key) /\
   source_nestInstType ctx hi key=INR(ni,ty) ==>
   source_frame(LENGTH vars)ty /\ source_knownVariables vars ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_INST_TYPE] THEN
  REPEAT(source_identity_match_case_tac THEN
    ASM_REWRITE_TAC[SOURCE_UNWRAP;SOURCE_BIND_INL;SOURCE_FAIL;distinctness "sum"]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum";PAIR_EQ] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_SPECIALIZE_BINDINGS THEN
  MAP_EVERY EXISTS_TAC[`source_keyArgs key`;`source_instantiateLevels(cv_lparams a0)(source_keyLevels key)(cv_type a0)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`env:kenv`;`source_keyName key`;`CIIndAll a0 a1`;`LENGTH(vars:kexpr list)`;`source_keyLevels key`]
     SOURCE_STORED_TYPE_FRAME) THEN ASM_REWRITE_TAC[toConstantVal] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_KNOWN_CLOSED THEN REWRITE_TAC[SOURCE_LEVELS_RANGE] THEN
    MP_TAC(SPEC `env:kenv` SOURCE_SCOPE_DECLARATION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL[`source_keyName key`;`CIIndAll a0 a1`]) THEN
    ASM_REWRITE_TAC[toConstantVal;SOURCE_CLOSED_WITH_PARAMS] THEN ASM_MESON_TAC[]]);;
let SOURCE_NEST_GROW_GROUP_BINDINGS = prove
 (`!names ctx env hi us ds grp out vars. source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)ds /\
   ALL(\p. source_frame(LENGTH vars)(SND p) /\ source_knownVariables vars(SND p))grp /\
   source_nestGrowGroup ctx hi us ds names grp=INR out ==>
   ALL(\p. source_frame(LENGTH vars)(SND p) /\ source_knownVariables vars(SND p))out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROW_GROUP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROW_GROUP;SOURCE_BIND_SUCCESS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `APPEND(grp:(kname#kexpr)list)[(h:kname,SND(x:num#kexpr))]`] THEN
  ASM_REWRITE_TAC[ALL_APPEND;ALL;SND] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`SourceNestKey h us ds`;
    `FST(x:num#kexpr)`;`SND(x:num#kexpr)`;`vars:kexpr list`]SOURCE_NEST_INST_TYPE_BINDINGS) THEN
  ASM_REWRITE_TAC[SOURCE_KEYARGS;PAIR]);;
let source_container_type_bindings_theorems=[
 "SOURCE_NEST_INST_TYPE_BINDINGS",SOURCE_NEST_INST_TYPE_BINDINGS;
 "SOURCE_NEST_GROW_GROUP_BINDINGS",SOURCE_NEST_GROW_GROUP_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER TYPE BINDINGS VERIFIED] %s\n%!" name)source_container_type_bindings_theorems;;
