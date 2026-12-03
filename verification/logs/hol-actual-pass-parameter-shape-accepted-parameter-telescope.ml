(* The original closed parameter telescope is exactly the reading of the
   parameter variables opened by the accepted block context builder. *)
open Con_leche;;
open Source_block_parameter_fit;;
open Source_block_telescope;;
open Source_former_checked;;
open Source_former_parameters;;
open Source_eta_names_block;;
open Source_generation_parameter_closure;;
open Source_accepted_context;;
open Source_accepted_stored_lfp;;
open Source_parameter_context;;
let SOURCE_ACTUAL_PASS_PARAMETER_SHAPE = prove
 (`!S priorval fe r p isRec q ctx holes iws outs.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) ==>
   source_readFields 0(MAP source_fvarTypeD(source_ctxParams ctx))=
    source_lfpParams(source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_CTOR_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find env)=INR(ctx,holes)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_passShape q`;`source_passFormers q`;`Env_find env`;`ctx:source_nest_ctx`;`holes:kexpr list`]
   SOURCE_BLOCK_NEST_PARAMS_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `first:constant_val`
   (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)))] THEN
  SUBGOAL_THEN `MEM(first:constant_val)(source_passFormers q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;
   `source_passFormers q`;`source_passShape q`;`first:constant_val`]SOURCE_BLOCK_INDS_MEMBER) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape`
   (X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `source_bs_nP(source_passShape q)=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_PARAMETER_COUNT];ALL_TAC] THEN
  SUBGOAL_THEN `source_readFields 0(MAP source_fvarTypeD(source_ctxParams ctx))=
    source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_bs_nP p`;`cv_type first`;`source_ctxParams ctx`;`tail:kexpr`;
     `source_formerParameters(source_bs_nP p)first`;`source_mkPis(source_formerIndices(source_bs_nP p)first)(ESort s)`]
     SOURCE_PARAMETER_CONTEXT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];
        ASM_MESON_TAC[];ASM_MESON_TAC[SOURCE_STORED_FORMER_PARAMETERS]];
      MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`source_flattenEnv fe`;`ctx:source_nest_ctx`;
   `iws:(kname->num)->num->num`;`source_passShape q`;`outs:((source_nest_kind list#kexpr)list)list`;
   `r:source_calls`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;`source_passFormers q`;
   `holes:kexpr list`;`first:constant_val`]SOURCE_ACCEPTED_STORED_LFP_PARAMETERS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[]]);;
let source_fitted_actual_pass_parameter_shape_theorems=[
 "SOURCE_ACTUAL_PASS_PARAMETER_SHAPE",SOURCE_ACTUAL_PASS_PARAMETER_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED ACTUAL PASS PARAMETER SHAPE VERIFIED] %s\n%!" name)source_fitted_actual_pass_parameter_shape_theorems;;
