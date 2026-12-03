(* The actual own-class branch retains the common source parameters,
   and the successful block pass derives their canonical variable slots. *)
open Con_leche;;
open Source_nest_context;;
open Source_generated_own_parameter_prefix;;
open Source_block_seed_run;;
open Source_accepted_parameters;;
open Source_pass_parameter_bindings;;
open Source_class_targets;;
open Source_class_records;;
open Source_former_parameters;;
open Source_block_telescope;;
open Source_checked_prefix_context;;
open Source_graph_recursor_value;;
let SOURCE_PASS_OWN_MAJOR_PREFIX = prove
 (`!r fe p isRec q env tys g c.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   c<LENGTH(source_genClasses g) /\ ~(source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor)=NONE) ==>
   source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)=source_passParams q /\
   source_boundVariables(source_passParams q) /\ LENGTH(source_passParams q)=source_bs_nP(source_passShape q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_genClasses g)c source_defaultMajor)(source_genClasses g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT;MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`env:kenv`;`source_passShape q`;`source_ctxParams ctx`;
    `source_passCtors q`;`source_passReading q`;`source_passClasses q`;`tys:kexpr list`;`source_passTable q`;`source_genClasses g`;
    `source_getDefault(source_genClasses g)c source_defaultMajor`]SOURCE_BLOCK_GENERATED_OWN_PREFIX) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_passParams q)=source_bs_nP(source_passShape q)` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC(MATCH_MP(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_PARAMETER_LENGTH)(ASSUME `source_checkBlockPass r fe p isRec=INR q`));ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(source_passParams q)` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC(MATCH_MP(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_PASS_PARAMETER_BINDINGS)(ASSUME `source_checkBlockPass r fe p isRec=INR q`));ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[ASSUME `source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)=source_take(source_bs_nP(source_passShape q))(source_ctxParams ctx)`;
    GSYM(ASSUME `source_passParams q=source_ctxParams ctx`);
    GSYM(ASSUME `LENGTH(source_passParams q)=source_bs_nP(source_passShape q)`)] THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE[APPEND_NIL](ISPECL[`source_passParams q`;`[]:kexpr list`]SOURCE_TAKE_APPEND_PREFIX)));;
let source_pass_own_major_prefix_theorems=["SOURCE_PASS_OWN_MAJOR_PREFIX",SOURCE_PASS_OWN_MAJOR_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS OWN MAJOR PREFIX VERIFIED] %s\n%!" name)source_pass_own_major_prefix_theorems;;
