(* Exact ordinary conclusion reading from source index bounds alone. *)
open Con_leche;;
open Source_reading_lift;;
open Source_ordinary_conclusion_reading;;
let SOURCE_ORDINARY_CONCLUSION_BOUNDED_READING = prove
 (`!g c x d fvs res xs S cval env phi rho.
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   LENGTH(xs:V list)=source_ctorNumFields x /\ source_fvarRange(source_motVar g c)<=d /\ source_bvarBound(source_motVar g c)=0 /\
   ALL(\e. source_fvarRange e<=d /\ source_bvarBound e=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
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
   [MP_TAC(SPECL[`d:num`;`source_motVar g c`;`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_BOUNDS_LIFT_READ) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\e. interp S cval env(source_readAt(d+source_ctorNumFields x)e)phi(source_consValues xs rho))
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=
    MAP(\e. interp S cval env(source_readAt d e)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;`d:num`;`xs:V list`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_BOUNDS_LIST_LIFT_READ) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ORDINARY_CONCLUSION;SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;MAP_APPEND;MAP;SPINE_APPS_APPEND;spine_apps] THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp]);;
let source_ordinary_bounded_reading_theorems=["SOURCE_ORDINARY_CONCLUSION_BOUNDED_READING",SOURCE_ORDINARY_CONCLUSION_BOUNDED_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE ORDINARY BOUNDED READING VERIFIED] %s\n%!" name)source_ordinary_bounded_reading_theorems;;
