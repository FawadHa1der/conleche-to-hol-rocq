(* Motive types also survive relocation of their newly opened index variables.
   The original former and parameter expressions remain unchanged. *)
open Con_leche;;
open Source_gen_depth_open;;
open Source_ordinary_depth;;
let SOURCE_INST_PIS_RANGE = prove
 (`!args e tail p. source_instPisWith args e=SOME tail /\ source_fvarRange e<=p /\
   ALL(\a. source_fvarRange a<=p)args ==> source_fvarRange tail<=p`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";SOURCE_FVARRANGE;UC_MAX_LE;ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `source_inst1 h 0 a1` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RANGE_INSTANTIATE_BOUND]);;
let SOURCE_GEN_MAJOR_PARTS = prove
 (`!g c d fvs major. source_genMajor g c d=SOME(fvs,major) <=> ?tail body.
   source_instPisWith(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))
    (source_getDefault(source_genFormerTys g)c(EBVar 0))=SOME tail /\
   source_openPisAtFvars(source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor))tail d=SOME(fvs,body) /\
   major=mkAppN(EConst(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))
     (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (APPEND(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))fvs)`,
  REWRITE_TAC[SOURCE_GEN_MAJOR;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME;injectivity "option";EXISTS_PAIR_THM;FST;SND;PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_GEN_MAJOR_SHIFT = prove
 (`!g c d fvs major p. source_genMajor g c d=SOME(fvs,major) /\ p<=d /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))<=p /\
   ALL(\a. source_fvarRange a<=p)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_genMajor g c(SUC d)=SOME(MAP(source_depthShift p)fvs,source_depthShift p major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_GEN_MAJOR_PARTS](ASSUME `source_genMajor g c d=SOME(fvs,major)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_fvarRange tail<=p` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_RANGE THEN
    MAP_EVERY EXISTS_TAC[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;
      `source_getDefault(source_genFormerTys g)c(EBVar 0)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_GEN_MAJOR_PARTS] THEN MAP_EVERY EXISTS_TAC[`tail:kexpr`;`source_depthShift p body`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`;`tail:kexpr`;`d:num`;
      `fvs:kexpr list`;`body:kexpr`;`p:num`]SOURCE_GEN_DEPTH_OPEN) THEN ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF];
    ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_APPS;SOURCE_DEPTH_SHIFT;MAP_APPEND;SOURCE_GEN_DEPTH_MAP_SELF]]);;
let SOURCE_MOTIVE_SHIFT = prove
 (`!g c d ty p. source_motiveTy g c d=SOME ty /\ p<=d /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))<=p /\
   ALL(\a. source_fvarRange a<=p)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_motiveTy g c(SUC d)=SOME(source_depthShift p ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_MOTIVE_TY;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option"]
    (ASSUME `source_motiveTy g c d=SOME ty`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_genMajor g c(SUC d)=SOME(MAP(source_depthShift p)fvs,source_depthShift p major)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_MAJOR_SHIFT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_MOTIVE_TY;SOURCE_OPTION_BIND;FST;SND] THEN
  MP_TAC(REWRITE_RULE[SOURCE_GEN_MAJOR_PARTS](ASSUME `source_genMajor g c d=SOME(fvs,major)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `MAP source_fvarTypeD(MAP(source_depthShift p)fvs)=MAP(source_depthShift p)(MAP source_fvarTypeD fvs)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_DEPTH_ANNOTATIONS THEN
    MAP_EVERY EXISTS_TAC[`source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`;`tail:kexpr`;`d:num`;`body:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD fvs`;`EForall major(ESort(source_genElim g))`;`d:num`;`p:num`]SOURCE_GEN_DEPTH_TELESCOPE) THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN MESON_TAC[]);;
let SOURCE_MOTIVE_DEPTH = prove
 (`!g c d ty. source_motiveTy g c d=SOME ty /\ source_fvarRange ty<=d /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))<=d /\
   ALL(\a. source_fvarRange a<=d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   !extra. source_motiveTy g c(d+extra)=SOME ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d+extra`;`ty:kexpr`;`d:num`]SOURCE_MOTIVE_SHIFT) THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF;LE_ADD]);;
let source_motive_depth_theorems=[
 "SOURCE_INST_PIS_RANGE",SOURCE_INST_PIS_RANGE;
 "SOURCE_GEN_MAJOR_PARTS",SOURCE_GEN_MAJOR_PARTS;
 "SOURCE_GEN_MAJOR_SHIFT",SOURCE_GEN_MAJOR_SHIFT;
 "SOURCE_MOTIVE_SHIFT",SOURCE_MOTIVE_SHIFT;
 "SOURCE_MOTIVE_DEPTH",SOURCE_MOTIVE_DEPTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MOTIVE DEPTH VERIFIED] %s\n%!" name)source_motive_depth_theorems;;
