(* The executed generated-type loop supplies the temporary recursor prefix
   bounds before any RHS is checked. Fresh names then preserve all metadata
   in the exact classFeR overlay. *)
open Con_leche;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_bare_runtime_iota_shape;;
open Source_bare_class_model;;
open Source_rec_indices;;
open Source_rec_stage;;
let SOURCE_CHECKED_REC_PREFIX_BOUND = prove
 (`!r env g p incoming classes gens i cv.
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens /\
   source_nthOption gens i=SOME cv ==>
   source_rulePrefixAt p i<=source_majorIdxAt p i+1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_bs_recs p`;`r:source_calls`;`env:kenv`;`g:source_class_gen`;
    `source_blockK p`;`incoming:constant_val list`;`classes:num list`;`gens:constant_val list`;
    `i:num`;`cv:constant_val`]SOURCE_CLASS_REC_TYPES_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cvi:constant_val`
    (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_blockRecAt p i=rc` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_bs_recs p)i=SOME rc` THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_BLOCK_REC_AT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`source_blockK p`;
    `rc:source_rec_shape`;`cvi:constant_val`;`c:num`;`cv:constant_val`]SOURCE_CLASS_REC_TYPE_LAYOUT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_RULE_PREFIX;SOURCE_BLOCK_MAJOR_INDEX] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ADD_ASSOC] THEN REWRITE_TAC[LE_ADD]);;
let SOURCE_CHECKED_CLASS_FER_RUNTIME_SHAPE = prove
 (`!r env g p incoming classes gens.
   source_runtimeIotaShape env /\ source_formersFresh env gens /\
   LENGTH(gens:constant_val list)=LENGTH(classes:num list) /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens ==>
   source_runtimeIotaShape(source_classFeR p(source_genClasses g)gens classes env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`gens:constant_val list`;`classes:num list`;`source_genClasses g`]SOURCE_CLASS_FER_DECLARATIONS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_FER] THEN MATCH_MP_TAC SOURCE_BARE_FOLD_RUNTIME_IOTA_SHAPE THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j<LENGTH(gens:constant_val list)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th->let l,r=dest_eq(concl th) in
      if r=`gens:constant_val list` then
       MP_TAC(AP_TERM `LENGTH:constant_val list->num` th) else failwith "declaration map") THEN
    REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN(fun th->REWRITE_TAC[GSYM th]) THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[LENGTH_MAP]);ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CHECKED_REC_PREFIX_BOUND THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`incoming:constant_val list`;
    `classes:num list`;`gens:constant_val list`;`EL j(gens:constant_val list)`] THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN]);;
let source_checked_bare_runtime_shape_theorems=[
 "SOURCE_CHECKED_REC_PREFIX_BOUND",SOURCE_CHECKED_REC_PREFIX_BOUND;
 "SOURCE_CHECKED_CLASS_FER_RUNTIME_SHAPE",SOURCE_CHECKED_CLASS_FER_RUNTIME_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED BARE RUNTIME SHAPE VERIFIED] %s\n%!" name)source_checked_bare_runtime_shape_theorems;;
