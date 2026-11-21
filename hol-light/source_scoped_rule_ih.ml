(* Successful ihParts and the checked raw field bounds establish the
   recursive lambda's own framing. Its reading uses the recorded call row. *)
open Con_leche;;
open Source_rule_ih_reading;;
open Source_call_row_bounds;;
let SOURCE_RULE_CALL_HEAD_BOUNDS = prove
 (`!g name us d. source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   LENGTH(source_genPrefix g)<=d ==>
   source_fvarRange(mkAppN(EConst name us)(source_rulePrefixVars g))<=d /\
   source_bvarBound(mkAppN(EConst name us)(source_rulePrefixVars g))=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `g:source_class_gen` SOURCE_RULE_PREFIX_BOUNDS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_APPS_RANGE THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_0] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `LENGTH(source_genPrefix g)` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN REWRITE_TAC[SOURCE_BVARBOUND] THEN ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_SCOPED_RULE_IH_READING = prove
 (`!g rd recOf us x fvs ws i t tele vs indices name ih S cval env phi rho prefix fields.
   source_getDefault(source_ctorKinds x)i SourceFieldOrdinary=SourceFieldRecursive t tele /\
   source_ihParts g t tele(source_getDefault ws i(EBVar 0))(LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   recOf t=SOME name /\ source_ruleIH g recOf us x fvs ws i=SOME(SOME ih) /\
   source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(fields:V list)=source_ctorNumFields x /\
   source_fvarRange(source_getDefault ws i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_getDefault ws i(EBVar 0))=0 /\
   source_fvarRange(source_getDefault fvs i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_getDefault fvs i(EBVar 0))=0 ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)ih)phi
     (source_consValues(APPEND prefix fields)rho)=
   source_namedCallHypothesis S cval env phi rho prefix fields(source_callRow g rd x fvs ws(i,(t,tele)))name us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`name:kname`;`us:klevel list`;
    `LENGTH(source_genPrefix g)+source_ctorNumFields x`]SOURCE_RULE_CALL_HEAD_BOUNDS) THEN
  ASM_REWRITE_TAC[LE_ADD] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`t:num`;`tele:num`;`source_getDefault ws i(EBVar 0)`;
    `source_getDefault fvs i(EBVar 0)`;`LENGTH(source_genPrefix g)+source_ctorNumFields x`;
    `vs:kexpr list`;`indices:kexpr list`;`mkAppN(EConst name us)(source_rulePrefixVars g)`]SOURCE_CALL_PARTS_BOUNDS) THEN
  ASM_REWRITE_TAC[MKAPPN_APPEND] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`x:source_class_ctor`;
    `fvs:kexpr list`;`ws:kexpr list`;`i:num`;`t:num`;`tele:num`;`vs:kexpr list`;`indices:kexpr list`;`name:kname`;`ih:kexpr`]
    SOURCE_RULE_IH_BODY) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
    `(i:num,(t:num,tele:num))`;`vs:kexpr list`;`indices:kexpr list`]SOURCE_CALL_ROW_PARTS) THEN
  ASM_REWRITE_TAC[FST;SND] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`MAP source_fvarTypeD vs`;`indices:kexpr list`;
    `mkAppN(source_getDefault fvs i(EBVar 0))vs`;`name:kname`;`us:klevel list`;`source_callRecursor rd t`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `prefix:V list`;`fields:V list`]SOURCE_NAMED_CALL_LAMBDA_READING) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;LENGTH_MAP;ADD_ASSOC;MKAPPN_APPEND]);;
let source_scoped_rule_ih_theorems=[
 "SOURCE_RULE_CALL_HEAD_BOUNDS",SOURCE_RULE_CALL_HEAD_BOUNDS;
 "SOURCE_SCOPED_RULE_IH_READING",SOURCE_SCOPED_RULE_IH_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SCOPED RULE IH VERIFIED] %s\n%!" name)source_scoped_rule_ih_theorems;;
