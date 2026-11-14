(* The actual generated recursor's whole telescope and result expression
   satisfy the closed-reading bounds derived from accepted readiness. *)
open Con_leche;;
open Source_major_reading_bounds;;
open Source_ready_rhs_values;;
let SOURCE_GEN_MAJOR_VARIABLE_BOUNDS = prove
 (`!g c d fvs major. source_genMajor g c d=SOME(fvs,major) ==>
   ALL(\v. source_fvarRange v<=d+LENGTH fvs /\ source_bvarBound v=0)fvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_OPEN_PIS_VARIABLE_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`tail:kexpr`;`body:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_READY_SELECTED_MOTVAR_BOUNDS = prove
 (`!g c s. source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s ==>
   source_fvarRange(source_motVar g c)<=LENGTH(source_genPrefix g) /\ source_bvarBound(source_motVar g c)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s<LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_MOT_VAR;SOURCE_SLOT_VAR;SOURCE_FVARRANGE;SOURCE_BVARBOUND;LE_SUC_LT] THEN
  ASM_MESON_TAC[SOURCE_READY_SLOT_BOUND]);;
let SOURCE_READY_RECURSOR_TELESCOPE = prove
 (`!g c s fvs major. source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) ==>
   source_rawFieldFrames 0(MAP source_eraseFVarTys(APPEND(source_genPrefix g)(APPEND(MAP source_fvarTypeD fvs)[major])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_READY_SELECTED_MAJOR_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP_APPEND;MAP;SOURCE_RAW_FIELD_FRAMES_APPEND;SOURCE_RAW_FIELD_FRAMES;LENGTH_MAP;ADD_CLAUSES;SOURCE_ERASE_FRAME] THEN
  ASM_MESON_TAC[SOURCE_GENERATION_READY]);;
let SOURCE_READY_RECURSOR_RESULT_BOUNDS = prove
 (`!g c s fvs major. source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) ==>
   source_fvarRange(mkAppN(source_motVar g c)(APPEND fvs[EFVar(LENGTH(source_genPrefix g)+LENGTH fvs)major]))<=
    LENGTH(APPEND(source_genPrefix g)(APPEND(MAP source_fvarTypeD fvs)[major])) /\
   source_bvarBound(mkAppN(source_motVar g c)(APPEND fvs[EFVar(LENGTH(source_genPrefix g)+LENGTH fvs)major]))=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`]SOURCE_READY_SELECTED_MOTVAR_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_VARIABLE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_APPS_RANGE THEN REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP;LENGTH;ALL_APPEND;ALL;SOURCE_FVARRANGE;ADD_CLAUSES;LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(source_genPrefix g)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list)` THEN REWRITE_TAC[LE_ADD;LE;LE_REFL];
      REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `v:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list)` THEN REWRITE_TAC[LE;LE_REFL] THEN ASM_MESON_TAC[ALL_MEM]];
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN ASM_REWRITE_TAC[ALL_APPEND;ALL;SOURCE_BVARBOUND] THEN ASM_MESON_TAC[ALL_MEM]]);;
let source_ready_recursor_bounds_theorems=[
 "SOURCE_GEN_MAJOR_VARIABLE_BOUNDS",SOURCE_GEN_MAJOR_VARIABLE_BOUNDS;
 "SOURCE_READY_SELECTED_MOTVAR_BOUNDS",SOURCE_READY_SELECTED_MOTVAR_BOUNDS;
 "SOURCE_READY_RECURSOR_TELESCOPE",SOURCE_READY_RECURSOR_TELESCOPE;
 "SOURCE_READY_RECURSOR_RESULT_BOUNDS",SOURCE_READY_RECURSOR_RESULT_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE READY RECURSOR BOUNDS VERIFIED] %s\n%!" name)source_ready_recursor_bounds_theorems;;
