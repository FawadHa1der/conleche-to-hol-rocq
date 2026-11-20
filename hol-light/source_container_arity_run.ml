(* Retain the actual container arity guard and the instance that supplied
   its index count, including the cache-hit path. *)
open Con_leche;;
open Source_nest_frames;;
open Source_container_instance_reading;;
let SOURCE_NEST_CONT_ARITY_RUN = prove
 (`!ctx r env rec prog kb n us args st out.
   source_nestCont ctx r env rec prog kb n us args st=INR out ==>
   ?np cs ni ty. source_nestContainer ctx n=SOME(np,cs) /\ np<=LENGTH args /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take np args))=INR(ni,ty) /\
    LENGTH args=np+ni`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`FST(x:num#(constant_val#num)list)`;`SND(x:num#(constant_val#num)list)`;
    `FST(x'''':num#kexpr)`;`SND(x'''':num#kexpr)`] THEN ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[NOT_LT]);;
let SOURCE_NEST_CONT_STORED_INDEX_COUNT = prove
 (`!ctx r env rec prog kb n us args st out cv caps np cs ps fs s.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\ LENGTH ps=np /\
   source_nestContainer ctx n=SOME(np,cs) /\ source_nestCont ctx r env rec prog kb n us args st=INR out ==>
   LENGTH(source_drop np args)=LENGTH fs /\ LENGTH args=np+LENGTH fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`args:kexpr list`;`st:source_nest_state`;
    `out:source_nest_kind#source_nest_state`]SOURCE_NEST_CONT_ARITY_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `np':num`(X_CHOOSE_THEN `cs':(constant_val#num)list`(X_CHOOSE_THEN `ni:num`
    (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `np':num=np` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option";PAIR_EQ];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
    `n:kname`;`us:klevel list`;`source_take np(args:kexpr list)`;`cv:constant_val`;`caps:ind_caps`;
    `ps:kexpr list`;`fs:kexpr list`;`s:klevel`;`ni:num`;`ty:kexpr`]SOURCE_CONTAINER_INSTANCE_ARITY) THEN
  ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_DROP_LENGTH;ADD_SUB2]);;
let source_container_arity_run_theorems=[
 "SOURCE_NEST_CONT_ARITY_RUN",SOURCE_NEST_CONT_ARITY_RUN;
 "SOURCE_NEST_CONT_STORED_INDEX_COUNT",SOURCE_NEST_CONT_STORED_INDEX_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER ARITY RUN VERIFIED] %s\n%!" name)source_container_arity_run_theorems;;
