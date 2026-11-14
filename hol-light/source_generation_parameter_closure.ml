(* Actual former validation and block-context opening supply both parameter
   values and their original binder annotations with loose-index closure. *)
open Con_leche;;
open Source_class_signature_closure;;
open Source_block_decl_scope;;
let SOURCE_CHECKED_FORMERS_BVAR_CLOSED = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   ALL(\cv. source_bvarBound(cv_type cv)=0)cvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_CHECKED_FORMERS_DECL_SCOPE) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[]);;
let SOURCE_BLOCK_NEST_PARAMS_RUN = prove
 (`!p cvs find ctx holes. source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   ?cv ps body. source_nthOption cvs 0=SOME cv /\
    source_openPisAtFvars(source_bs_nP p)(cv_type cv)0=SOME(ps,body) /\ source_ctxParams ctx=ps`,
  REWRITE_TAC[SOURCE_BLOCK_NEST_CTX;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;
    EXISTS_PAIR_THM;FST;SND;injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_CTXPARAMS]);;
let SOURCE_BLOCK_NEST_PARAMS_BVAR_CLOSED = prove
 (`!p cvs find ctx holes. ALL(\cv. source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(\e. source_bvarBound e=0)(MAP source_fvarTypeD(source_ctxParams ctx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_NEST_PARAMS_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `ps:kexpr list`
   (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_bvarBound(cv_type cv)=0` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`cvs:constant_val list`;`0`;`cv:constant_val`;`\cv. source_bvarBound(cv_type cv)=0`]SOURCE_NTH_OPTION_ALL) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_bs_nP p`;`cv_type cv`;`0`;`ps:kexpr list`;`body:kexpr`]SOURCE_OPEN_BVAR_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_ACCEPTED_NEST_PARAMS_BVAR_CLOSED = prove
 (`!r env p isRec out cvs p1 ctx holes.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,holes) ==>
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(\e. source_bvarBound e=0)(MAP source_fvarTypeD(source_ctxParams ctx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_NEST_PARAMS_BVAR_CLOSED THEN
  MAP_EVERY EXISTS_TAC[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`;`holes:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CHECKED_FORMERS_BVAR_CLOSED]);;
let source_generation_parameter_closure_theorems=[
 "SOURCE_CHECKED_FORMERS_BVAR_CLOSED",SOURCE_CHECKED_FORMERS_BVAR_CLOSED;
 "SOURCE_BLOCK_NEST_PARAMS_RUN",SOURCE_BLOCK_NEST_PARAMS_RUN;
 "SOURCE_BLOCK_NEST_PARAMS_BVAR_CLOSED",SOURCE_BLOCK_NEST_PARAMS_BVAR_CLOSED;
 "SOURCE_ACCEPTED_NEST_PARAMS_BVAR_CLOSED",SOURCE_ACCEPTED_NEST_PARAMS_BVAR_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATION PARAMETER CLOSURE VERIFIED] %s\n%!" name)source_generation_parameter_closure_theorems;;
