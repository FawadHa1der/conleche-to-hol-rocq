(* Actual former checking and block-context opening construct the common
   parameter variables used by generated recursive calls. *)
open Con_leche;;
open Source_block_bindings;;
open Source_accepted_parameters;;
open Source_former_checked;;
open Source_block_seed_run;;
let SOURCE_BLOCK_PARAMETER_BINDINGS = prove
 (`!r env p isRec out cvs p1 find ctx hs.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs find=INR(ctx,hs) ==>
   source_boundVariables(source_ctxParams ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_blockNestCtx p1 cvs find=INR(ctx,hs)` THEN
  REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `opened:kexpr list#kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `?ms s. MEM ms(source_bs_members p) /\ source_checkBlockTele r env(source_bs_nP p)ms=INR(cv,s)`
     (X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `sort:klevel` STRIP_ASSUME_TAC)) THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER;SOURCE_NTH_OPTION_RUN;MEM_EL];
      ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE]];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CTXPARAMS] THEN
  MP_TAC(SPECL[`source_bs_nP p1`;`cv_type cv`;`FST(opened:kexpr list#kexpr)`;`SND(opened:kexpr list#kexpr)`]
    SOURCE_CLOSED_OPEN_BINDINGS) THEN ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[]);;
let SOURCE_PASS_PARAMETER_BINDINGS = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   source_boundVariables(source_passParams q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_FORMERS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `out:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BLOCK_PARAMETER_BINDINGS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `source_passFormers q`;`source_passShape q`;`Env_find(source_flattenEnv(source_passEnv q))`;`hs:kexpr list`] THEN
  ASM_REWRITE_TAC[]);;
let source_pass_parameter_bindings_theorems=[
 "SOURCE_BLOCK_PARAMETER_BINDINGS",SOURCE_BLOCK_PARAMETER_BINDINGS;
 "SOURCE_PASS_PARAMETER_BINDINGS",SOURCE_PASS_PARAMETER_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS PARAMETER BINDINGS VERIFIED] %s\n%!" name)source_pass_parameter_bindings_theorems;;
