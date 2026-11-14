(* Relocate freshly opened generated fields using the already verified
   source depth shift. Variables below the insertion point are unchanged. *)
open Con_leche;;
open Source_class_generate;;
open Source_parameter_comparison;;
open Source_shift_infer_guards;;
let SOURCE_GEN_DEPTH_OPEN = prove
 (`!n e d vs body p. source_openPisAtFvars n e d=SOME(vs,body) /\ p<=d ==>
   source_openPisAtFvars n(source_depthShift p e)(SUC d)=SOME(MAP(source_depthShift p)vs,source_depthShift p body)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `vs:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[MAP]];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_OPEN_PIS_SUC_RUN](ASSUME `source_openPisAtFvars(SUC n)e d=SOME(vs,body)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `more:kexpr list` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT;SOURCE_OPEN_PIS_FVARS;MAP] THEN
  SUBGOAL_THEN `source_openPisAtFvars n(source_inst1(EFVar(SUC d)(source_depthShift p A))0(source_depthShift p B))(SUC(SUC d))=
   SOME(MAP(source_depthShift p)more,source_depthShift p body)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM SOURCE_DEPTH_OPENING] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE];
    REWRITE_TAC[SOURCE_OPTION_MAP;FST;SND]]);;
let SOURCE_GEN_DEPTH_DOMAINS = prove
 (`!xs e ds p. source_targetPiDomsWith xs e=SOME ds ==>
   source_targetPiDomsWith(MAP(source_depthShift p)xs)(source_depthShift p e)=SOME(MAP(source_depthShift p)ds)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;injectivity "option";MAP] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:kexpr list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_DEPTH_SHIFT;SOURCE_TARGET_PI_DOMS_WITH;GSYM SOURCE_DEPTH_SHIFT_INST] THEN
  SUBGOAL_THEN `source_targetPiDomsWith(MAP(source_depthShift p)t)(source_depthShift p(source_inst1 h 0 a1))=
   SOME(MAP(source_depthShift p)rest)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];REWRITE_TAC[SOURCE_OPTION_MAP]]);;
let SOURCE_GEN_DEPTH_TELESCOPE = prove
 (`!fs body d p. p<=d ==>
   source_closeTelescope(MAP(source_depthShift p)fs)(SUC d)(source_depthShift p body)=
    source_depthShift p(source_closeTelescope fs d body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;SOURCE_CLOSE_TELESCOPE;SOURCE_DEPTH_SHIFT] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_ABSTRACT] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LE]);;
let SOURCE_GEN_DEPTH_ANNOTATIONS = prove
 (`!n e d vs body p. source_openPisAtFvars n e d=SOME(vs,body) /\ p<=d ==>
   MAP source_fvarTypeD(MAP(source_depthShift p)vs)=MAP(source_depthShift p)(MAP source_fvarTypeD vs)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `vs:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[MAP]];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_OPEN_PIS_SUC_RUN](ASSUME `source_openPisAtFvars(SUC n)e d=SOME(vs,body)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `more:kexpr list` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[MAP;SOURCE_DEPTH_SHIFT;SOURCE_FVAR_TYPE] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`source_inst1(EFVar d A)0 B`;`SUC d`;`body:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE]);;
let source_gen_depth_open_theorems=[
 "SOURCE_GEN_DEPTH_OPEN",SOURCE_GEN_DEPTH_OPEN;
 "SOURCE_GEN_DEPTH_DOMAINS",SOURCE_GEN_DEPTH_DOMAINS;
 "SOURCE_GEN_DEPTH_TELESCOPE",SOURCE_GEN_DEPTH_TELESCOPE;
 "SOURCE_GEN_DEPTH_ANNOTATIONS",SOURCE_GEN_DEPTH_ANNOTATIONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GEN DEPTH OPEN VERIFIED] %s\n%!" name)source_gen_depth_open_theorems;;
