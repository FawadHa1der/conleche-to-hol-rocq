(* Ordinary generated minor frames follow from the declared constructor
   and existing motive/parameter frames, including all fresh annotations. *)
open Con_leche;;
open Source_ordinary_depth;;
open Source_open_field_frames;;
open Source_hole_binding_scope;;
open Source_rule_split;;
let SOURCE_OPEN_PIS_FINAL_VARIABLES = prove
 (`!n e d vars body. source_frame d e /\ source_openPisAtFvars n e d=SOME(vars,body) ==>
   ALL(source_frame(d+n))vars`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame(SUC d)(source_inst1(EFVar d A)0 B)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];
      MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]];ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_MONO THEN EXISTS_TAC `SUC d` THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;LE_SUC;LE_ADD] THEN ASM_MESON_TAC[SOURCE_FRAME_NEW];
    FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`body:kexpr`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_ORDINARY_CONCLUSION_FRAME = prove
 (`!g c x d fvs res. source_frame d(source_ctorDeclared x) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   source_frame d(source_motVar g c) /\
   ALL(source_frame d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_frame(d+source_ctorNumFields x)(source_ordinaryConclusion g c x fvs res)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(d+source_ctorNumFields x)res /\ ALL(source_frame(d+source_ctorNumFields x))fvs`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES;SOURCE_OPEN_PIS_FINAL_VARIABLES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ORDINARY_CONCLUSION;SOURCE_FRAME_MKAPPN;ALL_APPEND;ALL;SOURCE_FRAME_CONSTANT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_MONO THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[LE_ADD];
    REWRITE_TAC[GSYM SOURCE_RULE_DROP] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP;SOURCE_FRAME_APP_ARGS];
    UNDISCH_TAC `ALL(source_frame d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_FRAME_MONO;LE_ADD];
    ASM_REWRITE_TAC[]]);;
let SOURCE_ORDINARY_MINOR_FRAME = prove
 (`!g c x d ty. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\ source_minorTy g c x d=SOME ty /\
   source_frame d(source_ctorDeclared x) /\ source_frame d(source_motVar g c) /\
   ALL(source_frame d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_frame d ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d:num`;`ty:kexpr`]SOURCE_ORDINARY_MINOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN REWRITE_TAC[LENGTH_MAP] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES];MATCH_MP_TAC SOURCE_ORDINARY_CONCLUSION_FRAME THEN ASM_REWRITE_TAC[]]);;
let source_ordinary_frames_theorems=[
 "SOURCE_OPEN_PIS_FINAL_VARIABLES",SOURCE_OPEN_PIS_FINAL_VARIABLES;
 "SOURCE_ORDINARY_CONCLUSION_FRAME",SOURCE_ORDINARY_CONCLUSION_FRAME;
 "SOURCE_ORDINARY_MINOR_FRAME",SOURCE_ORDINARY_MINOR_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY FRAMES VERIFIED] %s\n%!" name)source_ordinary_frames_theorems;;
