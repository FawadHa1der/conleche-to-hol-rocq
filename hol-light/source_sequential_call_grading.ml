(* The actual minor and prior fitted IH arguments grade the actual current
   recursive call body after any fitting arguments of its field telescope. *)
open Con_leche;;
open Source_call_base_type;;
open Source_minor_ih_grading;;
open Source_call_body_grading;;
let SOURCE_SEQUENTIAL_CALL_BODY_GRADE = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho fields prior l vs indices args.
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=d+LENGTH ihs /\
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0 /\
   GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi rho /\
   source_spineFit S cval env phi rho(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields /\
   l<LENGTH(source_ihRows x) /\ source_callRowReady g x fvs ws l /\
   source_spineFit S cval env phi(source_consValues fields rho)(source_take l(source_readFields d ihs))prior /\
   source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))d=SOME(vs,indices) /\
   source_spineFit S cval env phi(source_consValues fields rho)(source_readFields d(MAP source_fvarTypeD vs))args ==>
   source_gradedTy S cval env phi(source_consValues args(source_consValues fields rho))
    (source_readAt(d+LENGTH vs)(mkAppN(source_motVar g(FST(SND q)))
      (APPEND indices[mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs])))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
  SUBGOAL_THEN `LENGTH(ihs:kexpr list)=LENGTH(source_ihRows x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH;LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
  SUBGOAL_THEN `source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME(EL l ihs)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_ihRows x))`;
      `source_ihType g x(LENGTH(source_genPrefix g))fvs ws`;`ihs:kexpr list`;`l:num`]SOURCE_OPTION_MAPM_EL) THEN
    ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;`l:num`;`EL l(ihs:kexpr list)`]
    SOURCE_READY_IH_BASE_TYPE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(prior:V list)=l` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`source_take l(source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs)`;
      `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(fields:V list)rho`;
      `prior:V list`]SOURCE_SPINE_FIT_LENGTH) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_TAKE_LENGTH_EQ;SOURCE_READ_FIELDS_LENGTH;LT_IMP_LE];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;
    `ws:kexpr list`;`ihs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `fields:V list`;`prior:V list`;`l:num`]SOURCE_GENERATED_MINOR_IH_GRADE) THEN
  ASM_REWRITE_TAC[ADD_ASSOC] THEN ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0)`;
    `source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0)`;
    `LENGTH(source_genPrefix g)+source_ctorNumFields x`;`EL l(ihs:kexpr list)`;`vs:kexpr list`;`indices:kexpr list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(fields:V list)rho`;
    `prior:V list`;`args:V list`]SOURCE_CALL_IH_BODY_GRADE) THEN
  ASM_REWRITE_TAC[ADD_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `source_callRowReady g x fvs ws l` THEN REWRITE_TAC[SOURCE_CALL_ROW_READY;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let source_sequential_call_grading_theorems=["SOURCE_SEQUENTIAL_CALL_BODY_GRADE",SOURCE_SEQUENTIAL_CALL_BODY_GRADE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL CALL GRADING VERIFIED] %s\n%!" name)source_sequential_call_grading_theorems;;
