(* Accepted class membership selects a real motive binder; fitted prefix
   reading supplies its actual generated major opening. *)
open Con_leche;;
open Source_generated_class_bounds;;
open Source_ready_motive_reading;;
let SOURCE_PASS_SELECTED_MOTIVE = prove
 (`!r fe p isRec q g t. source_checkBlockPass r fe p isRec=INR q /\
   source_genSlots g=source_readSlots(source_passReading q) /\ MEM t(source_readClasses(source_passReading q)) ==>
   ?s. source_motiveSlot(SourceClassRead(source_genSlots g)[])t=SOME s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_classRead(source_bs_nP(source_passShape q))
    (source_classNPcOf(source_passShape q)(source_flattenEnv(source_passEnv q)))
    (source_bs_recs(source_passShape q))=SOME(source_passReading q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`source_bs_nP(source_passShape q)`;
    `source_classNPcOf(source_passShape q)(source_flattenEnv(source_passEnv q))`;
    `source_bs_recs(source_passShape q)`;`source_passReading q`]SOURCE_CLASS_READ_CLASS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `t<LENGTH(source_motivePositions(source_genSlots g))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_MOTIVE_POSITIONS_COUNT;SOURCE_CLASSES;SOURCE_READ_SLOTS] THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_CLASSES];ALL_TAC] THEN
  EXISTS_TAC `EL t(source_motivePositions(source_genSlots g))` THEN
  REWRITE_TAC[SOURCE_MOTIVE_SLOT;SOURCE_READ_SLOTS;SOURCE_NTH_OPTION] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_genSlots g=source_readSlots(source_passReading q)`)] THEN
  SIMP_TAC[ASSUME `t<LENGTH(source_motivePositions(source_genSlots g))`]);;
let SOURCE_READY_SELECTED_MAJOR_RUN = prove
 (`!g t s S cval env phi rho prefix.
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])t=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix ==>
   ?fvs major. source_genMajor g t(LENGTH(source_genPrefix g))=SOME(fvs,major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`t:num`;`s:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`prefix:V list`]SOURCE_READY_SELECTED_MOTIVE_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `source_motiveTy g t(LENGTH(source_genPrefix g))=SOME ty` THEN
  REWRITE_TAC[SOURCE_MOTIVE_TY;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[]);;
let source_selected_motive_run_theorems=[
 "SOURCE_PASS_SELECTED_MOTIVE",SOURCE_PASS_SELECTED_MOTIVE;
 "SOURCE_READY_SELECTED_MAJOR_RUN",SOURCE_READY_SELECTED_MAJOR_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SELECTED MOTIVE RUN VERIFIED] %s\n%!" name)source_selected_motive_run_theorems;;
