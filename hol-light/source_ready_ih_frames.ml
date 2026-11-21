(* Actual recursive rows bound each generated IH before the preceding IH
   values are supplied, and therefore determine its entire source frame. *)
open Con_leche;;
open Source_generated_ih_spine;;
open Source_ready_result_bounds;;
let SOURCE_READY_IH_TYPE_BOUNDS = prove
 (`!g x fvs ws l ty.
   source_callRowReady g x fvs ws l /\
   source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME ty ==>
   source_fvarRange ty<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ty=0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CALL_ROW_READY;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `baseTy=source_closeTelescope(MAP source_fvarTypeD vs)(LENGTH(source_genPrefix g)+source_ctorNumFields x)
    (mkAppN(source_motVar g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))
     (APPEND idx[mkAppN(source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))vs]))` THEN
  SUBGOAL_THEN `source_callIHType g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
    (SND(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
    (source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))
    (source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME baseTy` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CALL_IH_TYPE;SOURCE_OPTION_BIND;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME baseTy` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IH_TYPE_BASE THEN
    EXISTS_TAC `source_getDefault(source_ihRows x)l(0,(0,0))` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ty:kexpr=baseTy` SUBST1_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CALL_IH_TYPE_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0)`;
    `source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0)`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_BOUNDED_ERASED_FIELDS_FRAME = prove
 (`!fs d. ALL(\e. source_fvarRange e<=d /\ source_bvarBound e=0)fs ==>
   source_rawFieldFrames d(MAP source_eraseFVarTys fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP;SOURCE_RAW_FIELD_FRAMES;SOURCE_ERASE_FRAME] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `d:num` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];REWRITE_TAC[LE;LE_REFL]];
    ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_READY_RECURSIVE_FIELDS_FRAME = prove
 (`!g c x fvs res ws ihs.
   source_generationReady g /\ MEM x(source_getDefault(source_genCtors g)c []) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l) ==>
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP_APPEND;SOURCE_RAW_FIELD_FRAMES_APPEND;LENGTH_MAP] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`fvs:kexpr list`;`res:kexpr`]
      SOURCE_READY_OPENED_CTOR_BOUNDS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_BOUNDED_ERASED_FIELDS_FRAME THEN
  MATCH_MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_ihRows x))`;
    `source_ihType g x(LENGTH(source_genPrefix g))fvs ws`;`ihs:kexpr list`;
    `\ty. source_fvarRange ty<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ty=0`]
    SOURCE_OPTION_MAPM_ALL) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`l:num`;`ty:kexpr`] THEN
  REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_READY_IH_TYPE_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`ws:kexpr list`;`l:num`] THEN ASM_MESON_TAC[]);;
let source_ready_ih_frames_theorems=[
 "SOURCE_READY_IH_TYPE_BOUNDS",SOURCE_READY_IH_TYPE_BOUNDS;
 "SOURCE_BOUNDED_ERASED_FIELDS_FRAME",SOURCE_BOUNDED_ERASED_FIELDS_FRAME;
 "SOURCE_READY_RECURSIVE_FIELDS_FRAME",SOURCE_READY_RECURSIVE_FIELDS_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READY IH FRAMES VERIFIED] %s\n%!" name)source_ready_ih_frames_theorems;;
