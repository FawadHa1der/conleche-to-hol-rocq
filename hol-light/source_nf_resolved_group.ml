(* Every mutual-group name in the actual growing lookup is resolved.
   The initial name is supplied by the executed container lookup. *)
open Con_leche;;
open Source_positivity_group_name_resolution;;
open Source_nest_frames;;
open Source_lambda;;
open Source_nest_records;;
let SOURCE_NEST_GROW_GROUP_NAMES_RESOLVED = prove
 (`!names ctx env hi us ds grp out. source_ctxFind ctx=Env_find env /\
   ALL(source_resolved env)(MAP FST grp) /\
   source_nestGrowGroup ctx hi us ds names grp=INR out ==>
   ALL(source_resolved env)(MAP FST out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROW_GROUP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "group_tail") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_GROW_GROUP;SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_resolved env(h:kname)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`SourceNestKey h us ds`;
      `FST(x:num#kexpr)`;`SND(x:num#kexpr)`]SOURCE_NEST_INST_NAME_RESOLVED) THEN
    REWRITE_TAC[SOURCE_KEYNAME] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  USE_THEN "group_tail"(MP_TAC o SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;
   `us:klevel list`;`ds:kexpr list`;`APPEND(grp:(kname#kexpr)list)[(h:kname,SND(x:num#kexpr))]`;
   `out:(kname#kexpr)list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MAP_APPEND;MAP;FST;ALL_APPEND;ALL];DISCH_THEN ACCEPT_TAC]);;
let source_nf_resolved_group_theorems=["SOURCE_NEST_GROW_GROUP_NAMES_RESOLVED",SOURCE_NEST_GROW_GROUP_NAMES_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESOLVED GROUP VERIFIED] %s\n%!" name)source_nf_resolved_group_theorems;;
