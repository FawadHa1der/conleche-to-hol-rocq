(* Scope of the actual recursive lambda follows from its executed ihParts
   opening and the unchanged common argument prefix. *)
open Con_leche;;
open Source_scoped_rule_ih;;
open Source_generated_lambdas;;
let SOURCE_RULE_IH_BOUNDS = prove
 (`!g recOf us x fvs ws i t tele vs indices name ih.
   source_getDefault(source_ctorKinds x)i SourceFieldOrdinary=SourceFieldRecursive t tele /\
   source_ihParts g t tele(source_getDefault ws i(EBVar 0))(LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   recOf t=SOME name /\ source_ruleIH g recOf us x fvs ws i=SOME(SOME ih) /\
   source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_fvarRange(source_getDefault ws i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_getDefault ws i(EBVar 0))=0 /\
   source_fvarRange(source_getDefault fvs i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_getDefault fvs i(EBVar 0))=0 ==>
   source_fvarRange ih<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ih=0`,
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
  REWRITE_TAC[GSYM SOURCE_ERASE_FRAME;SOURCE_ERASE_CLOSE_LAMS] THEN
  MATCH_MP_TAC SOURCE_CLOSE_LAMS_FRAME THEN ASM_REWRITE_TAC[SOURCE_ERASE_FRAME;LENGTH_MAP;MKAPPN_APPEND]);;
let source_rule_ih_bounds_theorems=["SOURCE_RULE_IH_BOUNDS",SOURCE_RULE_IH_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RULE IH BOUNDS VERIFIED] %s\n%!" name)source_rule_ih_bounds_theorems;;
