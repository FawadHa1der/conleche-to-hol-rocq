(* Frames of the source-generated index telescope and major application
   derive from the original former and supplied parameters. *)
open Con_leche;;
open Source_motive_depth;;
open Source_ordinary_frames;;
let SOURCE_INST_PIS_FRAME = prove
 (`!args e tail d. ALL(source_frame d)args /\ source_frame d e /\ source_instPisWith args e=SOME tail ==>
   source_frame d tail`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`tail:kexpr`;`d:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]);;
let SOURCE_GENERATED_MAJOR_FRAMES = prove
 (`!g c d fvs major. source_genMajor g c d=SOME(fvs,major) /\
   source_frame d(source_getDefault(source_genFormerTys g)c(EBVar 0)) /\
   ALL(source_frame d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_rawFieldFrames d(MAP source_fvarTypeD fvs) /\ source_frame(d+LENGTH fvs)major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_frame d tail` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_FRAME THEN
    MAP_EVERY EXISTS_TAC[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;
      `source_getDefault(source_genFormerTys g)c(EBVar 0)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FRAME_MKAPPN;SOURCE_FRAME_CONSTANT;ALL_APPEND] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ALL(source_frame d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_FRAME_MONO;LE_ADD];
    ASM_MESON_TAC[SOURCE_OPEN_PIS_FINAL_VARIABLES]]);;
let SOURCE_GENERATED_MOTIVE_TYPE_FRAME = prove
 (`!g c d ty. source_motiveTy g c d=SOME ty /\
   source_frame d(source_getDefault(source_genFormerTys g)c(EBVar 0)) /\
   ALL(source_frame d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_frame d ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_MOTIVE_TY;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option"]
    (ASSUME `source_motiveTy g c d=SOME ty`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD fvs)d(EForall major(ESort(source_genElim g)))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN REWRITE_TAC[LENGTH_MAP] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GENERATED_MAJOR_FRAMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_WSCOPED;SOURCE_BVARBOUND;LE_0;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM]);;
let source_generated_major_frames_theorems=[
 "SOURCE_INST_PIS_FRAME",SOURCE_INST_PIS_FRAME;
 "SOURCE_GENERATED_MAJOR_FRAMES",SOURCE_GENERATED_MAJOR_FRAMES;
 "SOURCE_GENERATED_MOTIVE_TYPE_FRAME",SOURCE_GENERATED_MOTIVE_TYPE_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED MAJOR FRAMES VERIFIED] %s\n%!" name)source_generated_major_frames_theorems;;
