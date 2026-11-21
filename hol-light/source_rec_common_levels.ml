(* The executed recursor pins and aligned type/rule loops give every
   generated declaration the same exact universe parameter list. *)
open Con_leche;;
open Source_rec_selected_assignment;;
open Source_rec_names;;
let SOURCE_REC_COMMON_LPS = new_definition
 `source_recCommonLps p=if source_bs_large p then CONS(source_bs_elim p)(source_blockLps p) else source_blockLps p`;;
let SOURCE_STORED_REC_COMMON_LPS = prove
 (`!r env envR p g incoming classes gens recOf rows j q.
   source_blockRecLpsOk p /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens classes=INR rows /\ source_nthOption rows j=SOME q ==>
   cv_lparams(FST q)=source_recCommonLps p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`gens:constant_val list`;`classes:num list`;`r:source_calls`;`env:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `j:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_CLASS_RECS_RULES_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`source_bs_recs p`;`r:source_calls`;`env:kenv`;`g:source_class_gen`;`source_blockK p`;
    `incoming:constant_val list`;`classes:num list`;`gens:constant_val list`;`j:num`;
    `FST(q:constant_val#source_target_major#kexpr list)`]SOURCE_CLASS_REC_TYPES_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `c':num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `MEM(rc:source_rec_shape)(source_bs_recs p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams(FST(q:constant_val#source_target_major#kexpr list))=cv_lparams(source_rs_cvR rc)` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_REC_TY_GENERATED];ALL_TAC] THEN
  UNDISCH_TAC `source_blockRecLpsOk p` THEN
  REWRITE_TAC[SOURCE_BLOCK_REC_LPS_OK;GSYM ALL_MEM;GSYM SOURCE_REC_COMMON_LPS] THEN
  DISCH_THEN(MP_TAC o SPEC `rc:source_rec_shape`) THEN ASM_REWRITE_TAC[]);;
let SOURCE_ACCEPTED_REC_COMMON_LPS = prove
 (`!r env p nested params tbl rd ms cvs block rows envR g incoming gens recOf j q.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\
   source_nthOption rows j=SOME q ==>
   cv_lparams(FST q)=source_recCommonLps p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`envR:kenv`;`p:source_block_shape`;`g:source_class_gen`;
    `incoming:constant_val list`;`source_readClasses rd`;`gens:constant_val list`;`recOf:num->kname option`;
    `rows:(constant_val#source_target_major#kexpr list)list`;`j:num`;`q:constant_val#source_target_major#kexpr list`]
    SOURCE_STORED_REC_COMMON_LPS) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_GEN_REC_CHECK_GUARDS]);;
let source_rec_common_levels_theorems=["SOURCE_STORED_REC_COMMON_LPS",SOURCE_STORED_REC_COMMON_LPS;
 "SOURCE_ACCEPTED_REC_COMMON_LPS",SOURCE_ACCEPTED_REC_COMMON_LPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC COMMON LEVELS VERIFIED] %s\n%!" name)source_rec_common_levels_theorems;;
