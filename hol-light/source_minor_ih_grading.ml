(* The unchanged generated minor telescope grades each IH after the actual
   constructor fields and preceding IH values have been supplied. *)
open Con_leche;;
open Source_sequential_grading;;
open Source_recursive_minor_apply;;
open Source_recursor_major_grading;;
let SOURCE_GENERATED_MINOR_IH_GRADE = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho fields prior l.
   source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH ihs /\
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0 /\
   GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi rho /\
   source_spineFit S cval env phi rho(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields /\
   l<LENGTH ihs /\ source_spineFit S cval env phi(source_consValues fields rho)
    (source_take l(source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs))prior ==>
   source_gradedTy S cval env phi(source_consValues prior(source_consValues fields rho))
    (source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+l)(EL l ihs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `ty=source_closeTelescope(APPEND(MAP source_fvarTypeD fvs)ihs)(LENGTH(source_genPrefix g))
    (source_ordinaryConclusion g c x fvs res)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MINOR_TYPE_PARTS_EXACT THEN EXISTS_TAC `ws:kexpr list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_goodFields S cval env phi rho
    (APPEND(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))
      (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN
    EXISTS_TAC `source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(ihs:kexpr list))(source_ordinaryConclusion g c x fvs res)` THEN
    MP_TAC(SPECL[`APPEND(MAP source_fvarTypeD fvs)ihs`;`LENGTH(source_genPrefix g)`;
      `source_ordinaryConclusion g c x fvs res`]SOURCE_READ_CLOSE_TELESCOPE_BOUNDS) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP;ADD_ASSOC] THEN
    REWRITE_TAC[SOURCE_READ_FIELDS_APPEND;LENGTH_MAP] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th->REWRITE_TAC[ADD_ASSOC;GSYM th] THEN ASM_MESON_TAC[]);ALL_TAC] THEN
  MP_TAC(SPECL[`ihs:kexpr list`;`LENGTH(source_genPrefix g)+source_ctorNumFields x`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(fields:V list)rho`;
    `l:num`;`prior:V list`]SOURCE_GOOD_READ_FIELDS_PREFIX_GRADE) THEN
  ASM_REWRITE_TAC[ADD_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_GOOD_FIELDS_FITTING_TAIL THEN
  EXISTS_TAC `source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs)` THEN ASM_REWRITE_TAC[]);;
let source_minor_ih_grading_theorems=["SOURCE_GENERATED_MINOR_IH_GRADE",SOURCE_GENERATED_MINOR_IH_GRADE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MINOR IH GRADING VERIFIED] %s\n%!" name)source_minor_ih_grading_theorems;;
