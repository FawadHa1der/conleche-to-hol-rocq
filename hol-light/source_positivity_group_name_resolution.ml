(* Actual successful group instantiation resolves every mutual member name
   in the historical lookup environment. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_nest_context;;
open Source_nest_records;;
open Source_declaration_checks;;
open Source_inference;;
open Source_block_telescope;;
let SOURCE_NEST_INST_NAME_RESOLVED = prove
 (`!ctx env hi key ni ty.
   source_ctxFind ctx=Env_find env /\ source_nestInstType ctx hi key=INR(ni,ty) ==>
   source_resolved env(source_keyName key)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RESOLVED] THEN DISCH_TAC THEN
  UNDISCH_TAC `source_nestInstType ctx hi key=INR(ni,ty)` THEN
  ASM_REWRITE_TAC[SOURCE_NEST_INST_TYPE;SOURCE_UNWRAP;SOURCE_FAIL;SOURCE_BIND_INL;distinctness "sum"]);;
let SOURCE_POS_GROUP_NAMES_RESOLVED = prove
 (`!ctx env prog us ds grp.
   source_ctxFind ctx=Env_find env /\ source_posGroupInstances ctx prog us ds grp ==>
   ALL(source_resolved env)(MAP FST grp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM] THEN
  X_GEN_TAC `q:kname#kexpr` THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_POS_GROUP_INSTANCES](ASSUME `source_posGroupInstances ctx prog us ds grp`)) THEN
  DISCH_THEN(MP_TAC o SPEC `q:kname#kexpr`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_TAC `ni:num`)] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
   `SourceNestKey(FST(q:kname#kexpr))us ds`;`ni:num`;`SND(q:kname#kexpr)`]SOURCE_NEST_INST_NAME_RESOLVED) THEN
  REWRITE_TAC[SOURCE_KEYNAME] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_group_name_resolution_theorems=[
 "SOURCE_NEST_INST_NAME_RESOLVED",SOURCE_NEST_INST_NAME_RESOLVED;
 "SOURCE_POS_GROUP_NAMES_RESOLVED",SOURCE_POS_GROUP_NAMES_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP NAME RESOLUTION VERIFIED] %s\n%!" name)source_positivity_group_name_resolution_theorems;;
