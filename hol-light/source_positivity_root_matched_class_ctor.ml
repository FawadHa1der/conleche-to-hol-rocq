(* The actual caller comparison selects the exact root constructor record
   in the generated class filter, without replacing executed provenance. *)
open Con_leche;;
open Source_hole_readback;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_positivity_root_records;;
open Source_positivity_class_selection;;
open Source_generated_class_filter;;
open Source_target_comparison_reflexive;;
let SOURCE_POS_MATCHED_ROOT_CLASS_CTOR = prove
 (`!r normalEnv env ctx holes css tbl cs cv nf crest ks nds body ts p tys classes generated major.
   source_posRootRecords r normalEnv ctx holes css tbl /\ MEM cs css /\ MEM(cv,nf)cs /\
   source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest /\
   source_posDeriv r normalEnv ctx(SourcePosTele[](source_hiAt ctx 0)nf 0 crest ks nds body)ts /\
   source_classesNfs r env p tys tbl classes=INR generated /\ MEM major generated /\
   MEM(cv,nf)(source_majorCtors major) /\
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)
    (source_majorArgs major)(MAP LParam(source_ctxLps ctx))
    (MAP(source_replaceFVars(source_nestHoleImg ctx[]))(source_ctxParams ctx))=INR T ==>
   MEM(source_nestCtorNf ctx[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)cv nds body)
    (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs major))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posCtorRecords r normalEnv ctx tbl[](source_hiAt ctx 0)
    (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_POS_ROOT_RECORDS]
     (ASSUME `source_posRootRecords r normalEnv ctx holes css tbl`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC) THEN
    MP_TAC(REWRITE_RULE[GSYM ALL_MEM](ASSUME
     `ALL(source_posCtorRecords r normalEnv ctx tbl[](source_hiAt ctx 0)
       (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes)css`)) THEN
    DISCH_THEN(MP_TAC o SPEC `cs:(constant_val#num)list`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetMajorNfs r env p tys(source_majorOpeners major)(source_majorLevels major)
    (source_majorArgs major)(source_majorCtors major)tbl=INR(source_majorNfs major)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`classes:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;
     `tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`generated:source_target_major list`]SOURCE_CLASSES_NFS_FILTER_RUNS) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `major:source_target_major`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `[]:source_nest_hole list`;`source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;
   `source_ctxNames ctx`;`holes:kexpr list`;`cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`;`crest:kexpr`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;`p:source_block_shape`;`tys:kexpr list`;
   `source_majorOpeners major`;`source_majorLevels major`;`source_majorArgs major`;`source_majorCtors major`;
   `source_majorNfs major`]SOURCE_POS_RECORDED_CLASS_CTOR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_root_matched_class_ctor_theorems=[
 "SOURCE_POS_MATCHED_ROOT_CLASS_CTOR",SOURCE_POS_MATCHED_ROOT_CLASS_CTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT MATCHED CLASS CTOR VERIFIED] %s\n%!" name)source_positivity_root_matched_class_ctor_theorems;;
