(* The class-seed transformation replaces every canonical free variable
   with the actual parameter or member-hole binding, including annotations. *)
open Con_leche;;
open Source_crest_image_frames;;
let SOURCE_RESTORE_BINDINGS_FRAME = prove
 (`!xs e d. ALL(source_frame d)xs /\ source_fvarRange e<=LENGTH xs /\ source_bvarBound e=0 ==>
   source_frame d(source_replaceFVars(source_nthOption xs)e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_REPLACE_IMAGES_FRAME THEN
  EXISTS_TAC `LENGTH(xs:kexpr list)` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `EL i(xs:kexpr list)` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[ALL_MEM;MEM_EL];
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[ALL_MEM;MEM_EL;SOURCE_FRAME]]);;
let SOURCE_NEST_SEED_MIDDLE_BOUNDS = prove
 (`!ctx e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx ==>
   source_bvarBound(source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
     0(source_ctxNumParams ctx)e)=0 /\
   source_fvarRange(source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
     0(source_ctxNumParams ctx)e)<=source_hiAt ctx 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM LE] THEN MATCH_MP_TAC SOURCE_REPLACE_APPS_BOUND THEN ASM_REWRITE_TAC[LE_REFL] THEN
    MESON_TAC[SOURCE_CANON_SUB_BOUNDS];
    MATCH_MP_TAC SOURCE_REPLACE_APPS_RANGE THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL[`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxNumParams ctx`;
       `c:kname`;`us:klevel list`;`h:kexpr`]SOURCE_CANON_SUB_BOUNDS) THEN
      ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[];
      REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN ASM_MESON_TAC[LE_TRANS;LE_ADD]]]);;
let SOURCE_NEST_SEED_ARG_FRAME = prove
 (`!ctx holes e. LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\
   ALL(source_frame(source_hiAt ctx 0))(APPEND(source_ctxParams ctx)holes) /\
   source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx ==>
   source_frame(source_hiAt ctx 0)(source_replaceFVars(source_nestKeyMap(source_ctxParams ctx)holes)
    (source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
      0(source_ctxNumParams ctx)e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestKeyMap(source_ctxParams ctx)holes=source_nthOption(APPEND(source_ctxParams ctx)holes)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_KEY_MAP_APPEND];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RESTORE_BINDINGS_FRAME THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_NEST_SEED_MIDDLE_BOUNDS]);;
let SOURCE_NEST_SEED_ARGUMENTS_FRAMED = prove
 (`!ctx holes n us ds np. LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\
   ALL(source_frame(source_hiAt ctx 0))(APPEND(source_ctxParams ctx)holes) /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)ds ==>
   ALL(source_frame(source_hiAt ctx 0))(source_keyArgs(FST(source_nestSeedOf ctx holes n us ds np)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NEST_SEED_OF;FST;SOURCE_KEYARGS;ALL_MAP;o_DEF] THEN
  UNDISCH_TAC `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)ds` THEN
  MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
  BETA_TAC THEN MATCH_MP_TAC SOURCE_NEST_SEED_ARG_FRAME THEN ASM_REWRITE_TAC[]);;
let source_seed_argument_frames_theorems=[
 "SOURCE_RESTORE_BINDINGS_FRAME",SOURCE_RESTORE_BINDINGS_FRAME;
 "SOURCE_NEST_SEED_MIDDLE_BOUNDS",SOURCE_NEST_SEED_MIDDLE_BOUNDS;
 "SOURCE_NEST_SEED_ARG_FRAME",SOURCE_NEST_SEED_ARG_FRAME;
 "SOURCE_NEST_SEED_ARGUMENTS_FRAMED",SOURCE_NEST_SEED_ARGUMENTS_FRAMED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SEED ARGUMENT FRAMES VERIFIED] %s\n%!" name)source_seed_argument_frames_theorems;;
