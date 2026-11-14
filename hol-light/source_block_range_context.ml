(* Actual root-context construction preserves the declaration's parameter
   count and gives the exact bound needed by temporary-name restoration. *)
open Con_leche;;
open Source_block_parameter_frames;;
let SOURCE_BLOCK_CONTEXT_PARAMETER_COUNT = prove
 (`!p cvs find ctx holes. source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   source_ctxNumParams ctx=source_bs_nP p`,
  REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CTXNUMPARAMS]);;
let SOURCE_BLOCK_CONTEXT_PARAMETER_RANGE = prove
 (`!p cvs find ctx holes. ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_PARAMETER_COUNT];ALL_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_NEST_PARAMETER_BOUNDS) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_block_range_context_theorems=[
 "SOURCE_BLOCK_CONTEXT_PARAMETER_COUNT",SOURCE_BLOCK_CONTEXT_PARAMETER_COUNT;
 "SOURCE_BLOCK_CONTEXT_PARAMETER_RANGE",SOURCE_BLOCK_CONTEXT_PARAMETER_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK RANGE CONTEXT VERIFIED] %s\n%!" name)source_block_range_context_theorems;;
