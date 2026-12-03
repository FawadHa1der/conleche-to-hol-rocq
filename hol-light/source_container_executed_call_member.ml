(* An executed class index selects a current or prior stored member. *)
open Con_leche;;
open Source_container_generated_record;;
open Source_generated_class_bounds;;
open Source_generated_call_callee;;
open Source_generated_stored_maps;;

let SOURCE_CONTAINER_EXECUTED_CALL_MEMBER = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g t np.
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ MEM t(source_readClasses(source_passReading q)) ==>
   ?A i. MEM A blocks /\ source_nthOption(source_lfpNames A)i=
     SOME(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_passReading q`;`t:num`]SOURCE_CALL_RECURSOR_CLASS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`g:source_class_gen`]SOURCE_PASS_GENERATED_CLASS_BOUNDS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `t<LENGTH(source_genClasses g)` ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
    `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`source_passReading q`;`source_callRecursor(source_passReading q)t`;`np:num`]
    SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_MAJOR] THEN MESON_TAC[]);;
let source_container_executed_call_member_theorems=["SOURCE_CONTAINER_EXECUTED_CALL_MEMBER",SOURCE_CONTAINER_EXECUTED_CALL_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER EXECUTED CALL MEMBER VERIFIED] %s\n%!" name)source_container_executed_call_member_theorems;;
