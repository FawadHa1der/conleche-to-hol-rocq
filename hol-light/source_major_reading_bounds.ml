(* Generated major indices retain exactly their source reading. Original
   annotation shapes are replaced only through the proved erasure identity. *)
open Con_leche;;
open Source_ready_motive_reading;;
open Source_ready_rule_frames;;
let SOURCE_GENERATED_MAJOR_READING_BOUNDS = prove
 (`!g c d fvs major. source_genMajor g c d=SOME(fvs,major) /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))<=d /\
   source_bvarBound(source_getDefault(source_genFormerTys g)c(EBVar 0))=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   source_fvarRange major<=d+LENGTH fvs /\ source_bvarBound major=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_fvarRange tail<=d /\ source_bvarBound tail=0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_INST_PIS_RANGE THEN
      MAP_EVERY EXISTS_TAC[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;
        `source_getDefault(source_genFormerTys g)c(EBVar 0)`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
      MATCH_MP_TAC SOURCE_INST_PIS_BVAR_CLOSED THEN
      MAP_EVERY EXISTS_TAC[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;
        `source_getDefault(source_genFormerTys g)c(EBVar 0)`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\v. source_fvarRange v<=d+LENGTH fvs /\ source_bvarBound v=0)fvs` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_OPEN_PIS_VARIABLE_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`tail:kexpr`;`body:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_PIS_ERASED_FIELD_FRAMES THEN
    MAP_EVERY EXISTS_TAC[`source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`;`tail:kexpr`;`body:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_APPS_RANGE THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_0;ALL_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `d:num` THEN REWRITE_TAC[LE_ADD] THEN ASM_MESON_TAC[ALL_MEM];ASM_MESON_TAC[ALL_MEM]];
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN REWRITE_TAC[SOURCE_BVARBOUND;ALL_APPEND] THEN ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_READY_SELECTED_MAJOR_BOUNDS = prove
 (`!g c s fvs major. source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) ==>
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   source_fvarRange major<=LENGTH(source_genPrefix g)+LENGTH fvs /\ source_bvarBound major=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GENERATED_MAJOR_READING_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`c:num`] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_READY_FORMER_RANGE;LE_0];
    ASM_MESON_TAC[SOURCE_READY_SELECTED_FORMER_CLOSED];
    SUBGOAL_THEN `ALL(\a. source_fvarRange a<=source_genNumParams g)
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
     [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`0`]SOURCE_READY_MAJOR_RANGES) THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
    SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
     [UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY;SOURCE_GENERATION_CLOSED] THEN MESON_TAC[];ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_genNumParams g` THEN ASM_MESON_TAC[SOURCE_READY_PREFIX_LOWER;ALL_MEM];
      ASM_MESON_TAC[ALL_MEM]]]);;
let source_major_reading_bounds_theorems=[
 "SOURCE_GENERATED_MAJOR_READING_BOUNDS",SOURCE_GENERATED_MAJOR_READING_BOUNDS;
 "SOURCE_READY_SELECTED_MAJOR_BOUNDS",SOURCE_READY_SELECTED_MAJOR_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MAJOR READING BOUNDS VERIFIED] %s\n%!" name)source_major_reading_bounds_theorems;;
