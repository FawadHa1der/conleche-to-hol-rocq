(* Reading the actual ordinary generated conclusion exposes the motive
   and original named constructor applied to precisely the supplied fields. *)
open Con_leche;;
open Source_ordinary_values;;
open Source_generated_arguments;;
open Source_hole_satisfaction;;
let SOURCE_FRAME_LIST_LIFT_READ = prove
 (`!es d extra S cval env phi rho. ALL(source_frame d)es ==>
   MAP(\e. interp S cval env(source_readAt(d+LENGTH extra)e)phi(source_consValues extra rho))es=
   MAP(\e. interp S cval env(source_readAt d e)phi rho)es`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_HOLE_LIFT_READ THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_ORDINARY_CONCLUSION_READING = prove
 (`!g c x d fvs res xs S cval env phi rho.
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   LENGTH(xs:V list)=source_ctorNumFields x /\ source_frame d(source_motVar g c) /\
   ALL(source_frame d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   interp S cval env(source_readAt(d+source_ctorNumFields x)(source_ordinaryConclusion g c x fvs res))phi(source_consValues xs rho)=
   st_app S(spine_apps S(interp S cval env(source_readAt d(source_motVar g c))phi rho)
    (MAP(\e. interp S cval env(source_readAt(d+source_ctorNumFields x)e)phi(source_consValues xs rho))
      (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor))(getAppArgs res))))
    (spine_apps S(interp S cval env(source_readAt d(EConst(cv_name(source_ctorVal x))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))))phi rho)
      (APPEND(MAP(\e. interp S cval env(source_readAt d e)phi rho)
        (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(\e. interp S cval env(source_readAt(d+source_ctorNumFields x)e)phi(source_consValues xs rho))fvs=xs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_PIS_FIELD_VALUES THEN MAP_EVERY EXISTS_TAC[`source_ctorDeclared x`;`res:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt(d+source_ctorNumFields x)(source_motVar g c))phi(source_consValues xs rho)=
    interp S cval env(source_readAt d(source_motVar g c))phi rho` ASSUME_TAC THENL
   [MP_TAC(SPECL[`d:num`;`source_motVar g c`;`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_HOLE_LIFT_READ) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\e. interp S cval env(source_readAt(d+source_ctorNumFields x)e)phi(source_consValues xs rho))
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=
    MAP(\e. interp S cval env(source_readAt d e)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;`d:num`;`xs:V list`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_FRAME_LIST_LIFT_READ) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ORDINARY_CONCLUSION;SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;MAP_APPEND;MAP;SPINE_APPS_APPEND;spine_apps] THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp]);;
let source_ordinary_conclusion_reading_theorems=[
 "SOURCE_FRAME_LIST_LIFT_READ",SOURCE_FRAME_LIST_LIFT_READ;
 "SOURCE_ORDINARY_CONCLUSION_READING",SOURCE_ORDINARY_CONCLUSION_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY CONCLUSION READING VERIFIED] %s\n%!" name)source_ordinary_conclusion_reading_theorems;;
