(* The actual generated RHS applies its selected minor to constructor fields
   followed by the exact named recursive hypotheses in source order. *)
open Con_leche;;
open Source_recursive_rule_body;;
open Source_rule_ih_values;;
let SOURCE_NAMED_RULE_APPLY = prove
 (`!S cval env phi rho g rd recOf us c x rhs found fvs rest ws ihs prefix fields.
   SetTheory S /\ source_boundVariables(source_genParams g) /\
   LENGTH(source_genParams g)=source_genNumParams g /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
   source_classGenRule g recOf us c x=SOME rhs /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))) /\
   source_fvarRange(mkAppN(source_slotVar g(FST found))(APPEND fvs ihs))<=LENGTH(source_genPrefix g)+LENGTH fvs /\
   source_bvarBound(mkAppN(source_slotVar g(FST found))(APPEND fvs ihs))=0 /\
   source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
     (APPEND prefix fields) /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(fields:V list)=source_ctorNumFields x /\
   source_genNumParams g+FST found<LENGTH prefix /\
   (!i t tele. MEM(i,(t,tele))(source_ihRows x) ==>
    source_fvarRange(source_getDefault ws i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_getDefault ws i(EBVar 0))=0 /\
    source_fvarRange(source_getDefault fvs i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_getDefault fvs i(EBVar 0))=0) ==>
   spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)=
   spine_apps S(EL(source_genNumParams g+FST found)prefix)
    (APPEND fields(MAP(\row. source_namedCallHypothesis S cval env phi rho prefix fields
      (source_callRow g rd x fvs ws row)(source_ruleCalleeName recOf(FST(SND row)))us)(source_ihRows x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`c:num`;`x:source_class_ctor`;`rhs:kexpr`;
    `found:num#source_class_slot`;`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`ihs:kexpr list`;
    `prefix:V list`;`fields:V list`]SOURCE_RECURSIVE_RULE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`recOf:num->kname option`;`us:klevel list`;
    `x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;`ihs:kexpr list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `prefix:V list`;`fields:V list`]SOURCE_RULE_IH_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;
let source_named_rule_apply_theorems=["SOURCE_NAMED_RULE_APPLY",SOURCE_NAMED_RULE_APPLY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED RULE APPLY VERIFIED] %s\n%!" name)source_named_rule_apply_theorems;;
