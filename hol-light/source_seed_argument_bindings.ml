(* Seed restoration installs the real block bindings, including their
   annotations, so the canonical parameters satisfy the node invariant. *)
open Con_leche;;
open Source_seed_argument_frames;;
open Source_replacement_known;;
open Source_bound_variables;;
let SOURCE_RESTORE_BINDINGS_KNOWN = prove
 (`!xs e. source_boundVariables xs /\ source_fvarRange e<=LENGTH xs ==>
   source_knownVariables xs(source_replaceFVars(source_nthOption xs)e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_KNOWN_IMAGES THEN
  EXISTS_TAC `LENGTH(xs:kexpr list)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `EL i(xs:kexpr list)` THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MATCH_MP_TAC SOURCE_BOUND_VARIABLES_SELF THEN
  ASM_SIMP_TAC[MEM_EL]);;
let SOURCE_NEST_SEED_ARG_KNOWN = prove
 (`!ctx holes e. LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx ==>
   source_knownVariables(APPEND(source_ctxParams ctx)holes)
    (source_replaceFVars(source_nestKeyMap(source_ctxParams ctx)holes)
     (source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
       0(source_ctxNumParams ctx)e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestKeyMap(source_ctxParams ctx)holes=source_nthOption(APPEND(source_ctxParams ctx)holes)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_KEY_MAP_APPEND];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RESTORE_BINDINGS_KNOWN THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_NEST_SEED_MIDDLE_BOUNDS]);;
let SOURCE_NEST_SEED_ARGUMENT_BINDINGS = prove
 (`!ctx holes n us ds np. LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)ds ==>
   ALL(\a. source_frame(source_hiAt ctx 0)a /\ source_knownVariables(APPEND(source_ctxParams ctx)holes)a)
    (source_keyArgs(FST(source_nestSeedOf ctx holes n us ds np)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NEST_SEED_OF;FST;SOURCE_KEYARGS;ALL_MAP;o_DEF] THEN
  UNDISCH_TAC `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)ds` THEN
  MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_SEED_ARG_FRAME THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_FRAME];
    MATCH_MP_TAC SOURCE_NEST_SEED_ARG_KNOWN THEN ASM_REWRITE_TAC[]]);;
let source_seed_argument_bindings_theorems=[
 "SOURCE_RESTORE_BINDINGS_KNOWN",SOURCE_RESTORE_BINDINGS_KNOWN;
 "SOURCE_NEST_SEED_ARG_KNOWN",SOURCE_NEST_SEED_ARG_KNOWN;
 "SOURCE_NEST_SEED_ARGUMENT_BINDINGS",SOURCE_NEST_SEED_ARGUMENT_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEED ARGUMENT BINDINGS VERIFIED] %s\n%!" name)source_seed_argument_bindings_theorems;;
