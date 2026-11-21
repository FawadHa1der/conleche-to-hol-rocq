(* Actual instance checks propagate known source bindings through the
   canonical enclosing stack, without a separate hole-annotation premise. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_stack_variables;;
open Source_container_type_bindings;;
open Source_group_crest_bindings;;
let SOURCE_POS_GROUP_INSTANCE_BINDINGS = prove
 (`!ctx prog env us ds grp vars.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH vars=source_hiAt ctx(LENGTH prog) /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)ds /\
   source_posGroupInstances ctx prog us ds grp ==>
   ALL(\p. source_frame(LENGTH vars)(SND p) /\ source_knownVariables vars(SND p))grp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_GROUP_INSTANCES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?ni. source_nestInstType ctx(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(ni,SND p)`
   (X_CHOOSE_TAC `ni:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NEST_INST_TYPE_BINDINGS THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`env:kenv`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
    `SourceNestKey(FST(p:kname#kexpr))us ds`;`ni:num`] THEN
  ASM_REWRITE_TAC[SOURCE_KEYARGS] THEN
  UNDISCH_TAC `ALL(\a. source_frame(LENGTH(vars:kexpr list))a /\ source_knownVariables vars a)(ds:kexpr list)` THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_POS_STACK_GROUP_BOUND = prove
 (`!ctx prog base env us ds grp.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   source_boundVariables(source_posStackVariables ctx prog base) /\
   ALL(\a. source_frame(source_hiAt ctx(LENGTH prog))a /\
    source_knownVariables(source_posStackVariables ctx prog base)a)ds /\
   source_posGroupInstances ctx prog us ds grp ==>
   source_boundVariables(source_posStackVariables ctx(source_posGroupStack ctx prog us ds grp)base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_posStackVariables ctx prog base)=source_hiAt ctx(LENGTH prog)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_GROUP] THEN
  MP_TAC(SPECL[`source_posStackVariables ctx prog base`;`grp:(kname#kexpr)list`] SOURCE_ENUMERATED_GROUP_HOLES_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`env:kenv`;`us:klevel list`;`ds:kexpr list`;
    `grp:(kname#kexpr)list`;`source_posStackVariables ctx prog base`] SOURCE_POS_GROUP_INSTANCE_BINDINGS) THEN
  ASM_REWRITE_TAC[]);;
let source_positivity_stack_bindings_theorems=[
 "SOURCE_POS_GROUP_INSTANCE_BINDINGS",SOURCE_POS_GROUP_INSTANCE_BINDINGS;
 "SOURCE_POS_STACK_GROUP_BOUND",SOURCE_POS_STACK_GROUP_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY STACK BINDINGS VERIFIED] %s\n%!" name)source_positivity_stack_bindings_theorems;;
