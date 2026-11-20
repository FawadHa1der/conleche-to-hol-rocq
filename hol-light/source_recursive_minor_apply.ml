(* Application of the unchanged generated recursive minor. The conclusion
   has no dependence on the subsequently supplied IH arguments. *)
open Con_leche;;
open Source_generated_ih_spine;;
open Source_reading_telescope;;
open Source_rule_prefix_fit;;
let SOURCE_MINOR_TYPE_PARTS_EXACT = prove
 (`!g c x d ty fvs res ws ihs.
   source_minorTy g c x d=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x d fvs ws)(list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs ==>
   ty=source_closeTelescope(APPEND(MAP source_fvarTypeD fvs)ihs)d(source_ordinaryConclusion g c x fvs res)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_minorTy g c x d=SOME(source_closeTelescope(APPEND(MAP source_fvarTypeD fvs)ihs)d
    (source_ordinaryConclusion g c x fvs res))` MP_TAC THENL
   [REWRITE_TAC[SOURCE_MINOR_TYPE_PARTS] THEN MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN
    ASM_REWRITE_TAC[];ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[]]);;
let SOURCE_RECURSIVE_MINOR_APPLY = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho branch fields values.
   SetTheory S /\ source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0 /\
   st_mem S branch(interp S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi rho) /\
   source_spineFit S cval env phi rho(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields /\
   source_spineFit S cval env phi(source_consValues fields rho)
    (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs)values ==>
   st_mem S(spine_apps S branch(APPEND fields values))
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
     (source_ordinaryConclusion g c x fvs res))phi(source_consValues fields rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fields:V list)=source_ctorNumFields x /\ LENGTH(values:V list)=LENGTH(ihs:kexpr list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `ty=source_closeTelescope(APPEND(MAP source_fvarTypeD fvs)ihs)(LENGTH(source_genPrefix g))
    (source_ordinaryConclusion g c x fvs res)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SOURCE_MINOR_TYPE_PARTS_EXACT THEN EXISTS_TAC `ws:kexpr list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho
    (source_readFields(LENGTH(source_genPrefix g))(APPEND(MAP source_fvarTypeD fvs)ihs))(APPEND(fields:V list)values)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_READ_FIELDS_APPEND;LENGTH_MAP;SOURCE_SPINE_FIT_APPEND;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(MAP source_fvarTypeD fvs)ihs`;`LENGTH(source_genPrefix g)`;
    `source_ordinaryConclusion g c x fvs res`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`branch:V`;`APPEND(fields:V list)values`]SOURCE_GENERATED_MINOR_APPLY_READING) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP;ADD_ASSOC] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(source_genPrefix g)+source_ctorNumFields x` THEN ASM_REWRITE_TAC[LE_ADD];ALL_TAC] THEN
  MP_TAC(SPECL[`LENGTH(source_genPrefix g)+source_ctorNumFields x`;`source_ordinaryConclusion g c x fvs res`;`values:V list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(fields:V list)rho`]SOURCE_BOUNDS_LIFT_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[SOURCE_CONS_VALUES_APPEND;LENGTH_APPEND;LENGTH_MAP] THEN
    ASM_REWRITE_TAC[ADD_ASSOC] THEN REWRITE_TAC[th]));;
let source_recursive_minor_apply_theorems=[
 "SOURCE_MINOR_TYPE_PARTS_EXACT",SOURCE_MINOR_TYPE_PARTS_EXACT;
 "SOURCE_RECURSIVE_MINOR_APPLY",SOURCE_RECURSIVE_MINOR_APPLY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE MINOR APPLY VERIFIED] %s\n%!" name)source_recursive_minor_apply_theorems;;
