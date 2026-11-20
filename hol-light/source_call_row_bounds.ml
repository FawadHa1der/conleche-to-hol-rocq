(* The actual ihParts opening discharges the telescope/body side conditions
   of the call-domain reading, including higher-order recursive fields. *)
open Con_leche;;
open Source_call_domain_reading;;
open Source_opened_rule_bounds;;
open Source_ordinary_result_bounds;;
let SOURCE_CALL_PARTS_BOUNDS = prove
 (`!g t tele w f d vs indices motive.
   source_ihParts g t tele w d=SOME(vs,indices) /\
   source_fvarRange w<=d /\ source_bvarBound w=0 /\
   source_fvarRange f<=d /\ source_bvarBound f=0 /\
   source_fvarRange motive<=d /\ source_bvarBound motive=0 ==>
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD vs)) /\
   source_fvarRange(mkAppN motive(APPEND indices[mkAppN f vs]))<=d+LENGTH(vs:kexpr list) /\
   source_bvarBound(mkAppN motive(APPEND indices[mkAppN f vs]))=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_ihParts g t tele w d=SOME(vs,indices)` THEN
  REWRITE_TAC[SOURCE_IH_PARTS;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr list`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_openPisAtFvars tele w d=SOME(vs,leaf)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(vs:kexpr list)=tele` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\v. source_fvarRange v<=d+LENGTH(vs:kexpr list) /\ source_bvarBound v=0)vs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`tele:num`;`w:kexpr`;`d:num`;`vs:kexpr list`;`leaf:kexpr`]SOURCE_OPEN_PIS_VARIABLE_BOUNDS) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange leaf<=d+LENGTH(vs:kexpr list) /\ source_bvarBound leaf=0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL[`tele:num`;`w:kexpr`;`d:num`;`vs:kexpr list`;`leaf:kexpr`]SOURCE_OPEN_PIS_RESULT_RANGE) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`tele:num`;`w:kexpr`;`d:num`;`vs:kexpr list`;`leaf:kexpr`]SOURCE_OPEN_BVAR_CLOSED) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\v. source_fvarRange v<=d+LENGTH(vs:kexpr list))indices /\ ALL(\v. source_bvarBound v=0)indices`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`leaf:kexpr`;`d+LENGTH(vs:kexpr list)`]SOURCE_APP_ARGS_RANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `leaf:kexpr` SOURCE_APP_ARGS_BVAR_CLOSED) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `indices=source_drop(source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor))(getAppArgs leaf)` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL[`source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor)`;
       `\v:kexpr. source_fvarRange v<=d+LENGTH(vs:kexpr list)`;`getAppArgs leaf`]RULE_ALL_TAKE_DROP);
      MP_TAC(ISPECL[`source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor)`;
       `\v:kexpr. source_bvarBound v=0`;`getAppArgs leaf`]RULE_ALL_TAKE_DROP)] THEN
    ASM_REWRITE_TAC[SOURCE_RULE_DROP] THEN MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_PIS_ERASED_FIELD_FRAMES THEN
    MAP_EVERY EXISTS_TAC[`tele:num`;`w:kexpr`;`leaf:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_APPS_RANGE THEN REWRITE_TAC[ALL_APPEND;ALL] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[LE_ADD];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_APPS_RANGE THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[LE_ADD];ASM_MESON_TAC[ALL_MEM]];
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN ASM_REWRITE_TAC[ALL_APPEND;ALL] THEN
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_SCOPED_CALL_ROW_DOMAIN = prove
 (`!S cval env phi rho g rd x fvs ws q vs indices motive.
   source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   source_fvarRange(source_getDefault ws(FST q)(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_getDefault ws(FST q)(EBVar 0))=0 /\
   source_fvarRange(source_getDefault fvs(FST q)(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_getDefault fvs(FST q)(EBVar 0))=0 /\
   source_fvarRange motive<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound motive=0 ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
    (source_closeTelescope(MAP source_fvarTypeD vs)(LENGTH(source_genPrefix g)+source_ctorNumFields x)
      (mkAppN motive(APPEND indices[mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs]))))phi rho=
   source_callDomain S cval env phi(interp S cval env
      (source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)motive)phi rho)
    (source_callRow g rd x fvs ws q)rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CALL_ROW_DOMAIN THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(q:num#num#num))`;`SND(SND(q:num#num#num))`;
    `source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;`source_getDefault fvs(FST(q:num#num#num))(EBVar 0)`;
    `LENGTH(source_genPrefix g)+source_ctorNumFields x`;`vs:kexpr list`;`indices:kexpr list`;`motive:kexpr`]
    SOURCE_CALL_PARTS_BOUNDS) THEN RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN ASM_REWRITE_TAC[ADD_ASSOC]);;
let source_call_row_bounds_theorems=[
 "SOURCE_CALL_PARTS_BOUNDS",SOURCE_CALL_PARTS_BOUNDS;
 "SOURCE_SCOPED_CALL_ROW_DOMAIN",SOURCE_SCOPED_CALL_ROW_DOMAIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CALL ROW BOUNDS VERIFIED] %s\n%!" name)source_call_row_bounds_theorems;;
