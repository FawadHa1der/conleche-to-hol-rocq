(* The seed parameter shape is supplied by the context builder's actual
   telescope opening, including the annotation erasure used by comparison. *)
open Con_leche;;
open Source_block_bindings;;
open Source_block_crest;;
open Source_opened_placeholders;;
open Source_nest_records;;
let SOURCE_BLOCK_SEED_PARAMETER_SHAPE = prove
 (`!p cvs find ctx holes. source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 /\
   source_ctxNumParams ctx=source_bs_nP p /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  UNDISCH_TAC `source_blockNestCtx p cvs find=INR(ctx,holes)` THEN
  REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CTXPARAMS;SOURCE_CTXNUMPARAMS] THEN
  MATCH_MP_TAC SOURCE_OPEN_PIS_ERASED_VARIABLES THEN
  MAP_EVERY EXISTS_TAC[`cv_type cv`;`SND(q:kexpr list#kexpr)`] THEN ASM_REWRITE_TAC[PAIR]);;
let source_block_seed_parameter_shape_theorems=[
 "SOURCE_BLOCK_SEED_PARAMETER_SHAPE",SOURCE_BLOCK_SEED_PARAMETER_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK SEED PARAMETER SHAPE VERIFIED] %s\n%!" name)source_block_seed_parameter_shape_theorems;;
