(* The actual member-hole builder constructs an exact bound context from
   closed former declarations and the already opened parameter variables. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Source_nest_context;;
open Source_variable_context;;
open Source_bound_variables;;
open Source_hole_annotations;;
open Source_hole_binding_scope;;
open Source_hole_binding_append;;
let SOURCE_NEST_HOLES_LENGTH = prove
 (`!ctx hs. source_nestHoles ctx=SOME hs ==> LENGTH hs=LENGTH(source_ctxNames ctx)`,
  REWRITE_TAC[SOURCE_NEST_HOLES] THEN MESON_TAC[SOURCE_OPTION_MAPM_LENGTH;LENGTH_LIST_OF_SEQ]);;
let SOURCE_NEST_HOLES_BOUND = prove
 (`!ctx hs. LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\ source_boundVariables(source_ctxParams ctx) /\
   (!m cv caps. m<LENGTH(source_ctxNames ctx) /\
     source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
     source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0) /\
   source_nestHoles ctx=SOME hs ==> source_boundVariables(APPEND(source_ctxParams ctx)hs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BOUND_APPEND_ANNOTATIONS THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`j:num`;`x:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `j<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLES_LENGTH;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`hs:kexpr list`;`j:num`] SOURCE_HOLE_ANNOTATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(LENGTH(source_ctxParams ctx))ty /\ source_knownVariables(source_ctxParams ctx)ty` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SPECIALIZE_BINDINGS THEN MAP_EVERY EXISTS_TAC[`source_ctxParams ctx`;`cv_type cv`] THEN
    ASM_SIMP_TAC[SOURCE_CLOSED_FRAME;SOURCE_KNOWN_CLOSED] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_FRAME;SOURCE_BOUND_VARIABLES_SELF];ALL_TAC] THEN
  EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[injectivity "option"]);;
let source_hole_bindings_theorems = [
 "SOURCE_NEST_HOLES_LENGTH",SOURCE_NEST_HOLES_LENGTH;
 "SOURCE_NEST_HOLES_BOUND",SOURCE_NEST_HOLES_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE BINDINGS VERIFIED] %s\n%!" name)source_hole_bindings_theorems;;
