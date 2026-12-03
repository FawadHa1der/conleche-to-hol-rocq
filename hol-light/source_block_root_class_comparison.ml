(* The generated current-block class compares to the real root parameter
   vector using its executed own-class guards and actual telescope opening. *)
open Con_leche;;
open Source_generated_own_parameter_prefix;;
open Source_block_seed_parameter_shape;;
open Source_block_parameter_frames;;
open Source_block_bindings;;
open Source_nest_records;;
open Source_graph_recursor_value;;
open Source_positivity_root_class_selection;;
open Source_target_comparison_reflexive;;
let SOURCE_BLOCK_ROOT_CLASS_COMPARISON = prove
 (`!r env genEnv p cvs find ctx holes ctors rd classes tys tbl generated major.
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs find=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\ MEM major generated /\ ~(source_majorMember major=NONE) ==>
   source_targetClassMatch r genEnv p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    (MAP LParam(source_ctxLps ctx))(MAP(source_replaceFVars(source_nestHoleImg ctx[]))(source_ctxParams ctx))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`genEnv:kenv`;`p:source_block_shape`;`source_ctxParams ctx`;
    `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`classes:source_target_major list`;
    `tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`generated:source_target_major list`;`major:source_target_major`]
    SOURCE_BLOCK_GENERATED_OWN_PREFIX) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_SEED_PARAMETER_SHAPE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_NEST_PARAMETER_BOUNDS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_ctxLps ctx=source_blockLps p` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_BLOCK_NEST_CONTEXT_RUN](ASSUME `source_blockNestCtx p cvs find=INR(ctx,holes)`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CTXLPS];ALL_TAC] THEN
  SUBGOAL_THEN `source_take(source_bs_nP p)(source_ctxParams ctx)=source_ctxParams ctx` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`source_ctxParams ctx`;`[]:kexpr list`]SOURCE_TAKE_APPEND_PREFIX) THEN
    ASM_REWRITE_TAC[APPEND_NIL];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(source_replaceFVars(source_nestHoleImg ctx[]))(source_ctxParams ctx)=source_ctxParams ctx` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `MAP(\e:kexpr. e)(source_ctxParams ctx)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
      MATCH_MP_TAC SOURCE_POS_ROOT_PARAMETER_READBACK THEN
      MP_TAC(SPEC `e:kexpr`(REWRITE_RULE[GSYM ALL_MEM](ASSUME
       `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_ctxParams ctx)`))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REWRITE_TAC[MAP_ID]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TARGET_CLASS_REFL THEN
  ASM_REWRITE_TAC[]);;
let source_block_root_class_comparison_theorems=["SOURCE_BLOCK_ROOT_CLASS_COMPARISON",SOURCE_BLOCK_ROOT_CLASS_COMPARISON];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK ROOT CLASS COMPARISON VERIFIED] %s\n%!" name)source_block_root_class_comparison_theorems;;
