(* Canonical parameter annotations and full-former abstraction have exact
   binding provenance in the actual extended source variable context. *)
open Con_leche;;
open Source_target_abs_bindings;;
open Source_target_former_context;;
open Source_hole_binding_append;;
let SOURCE_TARGET_HOLES_BOUND = prove
 (`!vars tys. source_boundVariables vars /\
   ALL(\ty. source_fvarRange ty=0 /\ source_bvarBound ty=0)tys ==>
   source_boundVariables(APPEND vars(source_targetHoles tys(LENGTH vars)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BOUND_APPEND_ANNOTATIONS THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`i:num`;`x:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(tys:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_TARGET_HOLES_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `x=EFVar(LENGTH(vars:kexpr list)+i)(EL i(tys:kexpr list))` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL[`source_targetHoles tys(LENGTH(vars:kexpr list))`;`i:num`;`x:kexpr`;`EBVar 0`]
      SOURCE_GET_DEFAULT_NTH) THEN
    ASM_SIMP_TAC[SOURCE_TARGET_HOLE_AT;SOURCE_GET_DEFAULT] THEN MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `EL i(tys:kexpr list)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_fvarRange(EL i(tys:kexpr list))=0 /\ source_bvarBound(EL i tys)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CLOSED_FRAME;SOURCE_KNOWN_CLOSED]);;
let SOURCE_TARGET_CANON_KNOWN = prove
 (`!pfvs e. source_boundVariables pfvs /\ source_fvarRange e<=LENGTH pfvs ==>
   source_knownVariables pfvs(source_targetCanonParams pfvs e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_TARGET_CANON_PARAMS] THEN
  MATCH_MP_TAC SOURCE_KNOWN_IMAGES THEN EXISTS_TAC `LENGTH(pfvs:kexpr list)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `EL i(pfvs:kexpr list)` THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MATCH_MP_TAC SOURCE_BOUND_VARIABLES_SELF THEN
  ASM_MESON_TAC[MEM_EL]);;
let SOURCE_TARGET_CANON_BOUND = prove
 (`!pfvs e. source_boundVariables pfvs /\ source_bvarBound e=0 ==>
   source_bvarBound(source_targetCanonParams pfvs e)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_bvarBound(source_targetCanonParams pfvs e)<=0` MP_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_CANON_PARAMS] THEN MATCH_MP_TAC SOURCE_REPLACE_BOUND THEN
    ASM_REWRITE_TAC[LE_REFL] THEN MAP_EVERY X_GEN_TAC[`i:num`;`h:kexpr`] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_BOUND_VARIABLES_MEM THEN EXISTS_TAC `pfvs:kexpr list` THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];
    MESON_TAC[LE_0;LE_ANTISYM]]);;
let SOURCE_TARGET_PARAMETER_BINDINGS = prove
 (`!pfvs tys names us e. source_boundVariables pfvs /\
   ALL(\ty. source_fvarRange ty=0 /\ source_bvarBound ty=0)tys /\
   source_fvarRange e<=LENGTH pfvs /\ source_bvarBound e=0 ==>
   source_knownVariables(APPEND pfvs(source_targetHoles tys(LENGTH pfvs)))
    (source_targetAbs names us(source_targetHoles tys(LENGTH pfvs))(source_targetCanonParams pfvs e)) /\
   source_frame(LENGTH pfvs+LENGTH tys)
    (source_targetAbs names us(source_targetHoles tys(LENGTH pfvs))(source_targetCanonParams pfvs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables(APPEND pfvs(source_targetHoles tys(LENGTH pfvs)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_HOLES_BOUND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_knownVariables(APPEND pfvs(source_targetHoles tys(LENGTH pfvs)))
    (source_targetAbs names us(source_targetHoles tys(LENGTH pfvs))(source_targetCanonParams pfvs e))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_ABS_KNOWN THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_KNOWN_APPEND THEN MATCH_MP_TAC SOURCE_TARGET_CANON_KNOWN THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `h:kexpr` THEN DISCH_TAC THEN
      MATCH_MP_TAC SOURCE_BOUND_VARIABLES_SELF THEN ASM_REWRITE_TAC[MEM_APPEND]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH(pfvs:kexpr list)+LENGTH(tys:kexpr list)=
    LENGTH(APPEND pfvs(source_targetHoles tys(LENGTH pfvs)))` SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND;SOURCE_TARGET_HOLES_LENGTH];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_KNOWN_FRAME THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BOUND_VARIABLES;injectivity "kexpr"];
    ASM_SIMP_TAC[SOURCE_TARGET_ABS_BOUND;SOURCE_TARGET_CANON_BOUND;SOURCE_TARGET_HOLES;ALL_MAP;o_DEF;SOURCE_BVARBOUND;ALL_T]]);;
let source_target_parameter_bindings_theorems=[
 "SOURCE_TARGET_HOLES_BOUND",SOURCE_TARGET_HOLES_BOUND;
 "SOURCE_TARGET_CANON_KNOWN",SOURCE_TARGET_CANON_KNOWN;
 "SOURCE_TARGET_CANON_BOUND",SOURCE_TARGET_CANON_BOUND;
 "SOURCE_TARGET_PARAMETER_BINDINGS",SOURCE_TARGET_PARAMETER_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET PARAMETER BINDINGS VERIFIED] %s\n%!" name)source_target_parameter_bindings_theorems;;
