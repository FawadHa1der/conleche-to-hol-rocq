(* Accepted generation reads the shared original prefix through annotation
   erasure. The readAt identity is already proved; no original frame is assumed. *)
open Con_leche;;
open Source_rec_nonempty;;
open Source_pass_generator_closure;;
open Source_generated_prefix_closure;;
let SOURCE_BLOCK_PASS_PARAMETER_LENGTH = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   LENGTH(source_passParams q)=source_bs_nP(source_passShape q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP(source_passShape q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNUMPARAMS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY]);;
let SOURCE_ACCEPTED_PREFIX_READING_FRAMES = prove
 (`!r env g k rcs stream classes gens.
   source_generationClosed g /\ source_prefixBinders g=SOME(source_genPrefix g) /\ ~(rcs=[]) /\
   source_classRecTysOk r env g k rcs stream classes=INR gens ==>
   source_rawFieldFrames 0(MAP source_eraseFVarTys(source_genPrefix g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`rcs:source_rec_shape list`;`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;
    `stream:constant_val list`;`classes:num list`;`gens:constant_val list`]SOURCE_CLASS_REC_TYS_FIRST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cvi:constant_val`
    (X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `cv:constant_val` ASSUME_TAC)))) THEN
  MATCH_MP_TAC SOURCE_GENERATED_PREFIX_READING_FRAMES THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;`cvi:constant_val`;
    `c:num`;`cv:constant_val`] THEN ASM_REWRITE_TAC[]);;
let source_checked_prefix_context_theorems=[
 "SOURCE_BLOCK_PASS_PARAMETER_LENGTH",SOURCE_BLOCK_PASS_PARAMETER_LENGTH;
 "SOURCE_ACCEPTED_PREFIX_READING_FRAMES",SOURCE_ACCEPTED_PREFIX_READING_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CHECKED PREFIX CONTEXT VERIFIED] %s\n%!" name)source_checked_prefix_context_theorems;;
