(* Opening a generated constructor supplies exact variable bounds and
   erased-domain frames without assuming original annotation framing. *)
open Con_leche;;
open Source_reading_lambdas;;
open Source_generation_ready;;
let SOURCE_OPEN_PIS_VARIABLE_BOUNDS = prove
 (`!n e d fvs body. source_openPisAtFvars n e d=SOME(fvs,body) ==>
   ALL(\v. source_fvarRange v<=d+n /\ source_bvarBound v=0)fvs`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `more:kexpr list` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`body:kexpr`]) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_FVARRANGE;SOURCE_BVARBOUND;ADD_CLAUSES;LE_SUC;LE_ADD]);;
let SOURCE_OPEN_PIS_ERASED_FIELD_FRAMES = prove
 (`!n e d fvs body. source_fvarRange e<=d /\ source_bvarBound e=0 /\
   source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[MAP;SOURCE_RAW_FIELD_FRAMES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange A<=d /\ source_fvarRange B<=d /\ source_bvarBound A=0 /\ source_bvarBound B<=1`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FVARRANGE;UC_MAX_LE;SOURCE_BVARBOUND;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_inst1(EFVar d A)0 B)<=SUC d /\
    source_bvarBound(source_inst1(EFVar d A)0 B)=0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_REFL] THEN ASM_REWRITE_TAC[LE];
      MATCH_MP_TAC SOURCE_INSTANTIATE_BVAR_CLOSED THEN ASM_REWRITE_TAC[SOURCE_BVARBOUND]];ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_RAW_FIELD_FRAMES;SOURCE_ERASE_FRAME] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`source_inst1(EFVar d A)0 B`;`body:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_READY_RULE_BODY_BOUNDS = prove
 (`!g s n e fvs body. source_generationReady g /\ s<LENGTH(source_genSlots g) /\
   source_openPisAtFvars n e(LENGTH(source_genPrefix g))=SOME(fvs,body) ==>
   source_fvarRange(mkAppN(source_slotVar g s)fvs)<=LENGTH(source_genPrefix g)+LENGTH fvs /\
   source_bvarBound(mkAppN(source_slotVar g s)fvs)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=n` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\v. source_fvarRange v<=LENGTH(source_genPrefix g)+n /\ source_bvarBound v=0)fvs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_PIS_VARIABLE_BOUNDS THEN MAP_EVERY EXISTS_TAC[`e:kexpr`;`body:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_genNumParams g+s<LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
    UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_APPS_RANGE THEN ASM_REWRITE_TAC[SOURCE_SLOT_VAR;SOURCE_FVARRANGE;LE_SUC_LT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `LENGTH(source_genPrefix g)` THEN ASM_REWRITE_TAC[LE_ADD];
      ASM_MESON_TAC[ALL_MEM]];
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN REWRITE_TAC[SOURCE_SLOT_VAR;SOURCE_BVARBOUND] THEN ASM_MESON_TAC[ALL_MEM]]);;
let source_opened_rule_bounds_theorems=[
 "SOURCE_OPEN_PIS_VARIABLE_BOUNDS",SOURCE_OPEN_PIS_VARIABLE_BOUNDS;
 "SOURCE_OPEN_PIS_ERASED_FIELD_FRAMES",SOURCE_OPEN_PIS_ERASED_FIELD_FRAMES;
 "SOURCE_READY_RULE_BODY_BOUNDS",SOURCE_READY_RULE_BODY_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE OPENED RULE BOUNDS VERIFIED] %s\n%!" name)source_opened_rule_bounds_theorems;;
