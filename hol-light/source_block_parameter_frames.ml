(* Actual opening of the validated former gives the parameter variables
   their original annotation frames at the precise parameter-prefix length. *)
open Con_leche;;
open Source_generation_parameter_closure;;
open Source_ordinary_frames;;
let SOURCE_BLOCK_NEST_PARAMETER_FRAMES = prove
 (`!p cvs find ctx holes.
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   ALL(source_frame(source_bs_nP p))(source_ctxParams ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_NEST_PARAMS_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_frame 0(cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN
    MP_TAC(ISPECL[`cvs:constant_val list`;`0`;`cv:constant_val`;
      `\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0`]SOURCE_NTH_OPTION_ALL) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_bs_nP p`;`cv_type cv`;`0`;`ps:kexpr list`;`body:kexpr`]SOURCE_OPEN_PIS_FINAL_VARIABLES) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;
let SOURCE_BLOCK_NEST_PARAMETER_BOUNDS = prove
 (`!p cvs find ctx holes.
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_ctxParams ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_NEST_PARAMETER_FRAMES) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]);;
let source_block_parameter_frames_theorems=[
 "SOURCE_BLOCK_NEST_PARAMETER_FRAMES",SOURCE_BLOCK_NEST_PARAMETER_FRAMES;
 "SOURCE_BLOCK_NEST_PARAMETER_BOUNDS",SOURCE_BLOCK_NEST_PARAMETER_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK PARAMETER FRAMES VERIFIED] %s\n%!" name)source_block_parameter_frames_theorems;;
