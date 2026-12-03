(* Successful recursive rule execution and checked call readiness derive
   every scope premise of the actual named-lambda application equation. *)
open Con_leche;;
open Source_named_rule_apply;;
open Source_ready_rule_calls;;
open Source_ready_rhs_values;;
let SOURCE_READY_NAMED_RULE_VALUES = prove
 (`!S cval env phi rho g rd recOf us c x rhs found fvs rest ws ihs prefix fields.
   SetTheory S /\ source_generationReady g /\ source_boundVariables(source_genParams g) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
   source_classGenRule g recOf us c x=SOME rhs /\
   (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l) /\
   source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
     (APPEND prefix fields) /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) ==>
   spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)=
   spine_apps S(EL(source_genNumParams g+FST found)prefix)
    (APPEND fields(MAP(\row. source_namedCallHypothesis S cval env phi rho prefix fields
      (source_callRow g rd x fvs ws row)(source_ruleCalleeName recOf(FST(SND row)))us)(source_ihRows x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(found:num#source_class_slot)<LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SELECTED_MINOR_SLOT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_genParams g)=source_genNumParams g` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATION_READY];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fields:V list)=source_ctorNumFields x` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`APPEND(prefix:V list)fields`]SOURCE_SPINE_FIT_LENGTH) THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_APPEND;LENGTH_MAP;EQ_ADD_LCANCEL];ALL_TAC] THEN
  SUBGOAL_THEN `source_genNumParams g+FST(found:num#source_class_slot)<LENGTH(prefix:V list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_READY_SLOT_BOUND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames 0(MAP source_eraseFVarTys(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RULE_FIELDS_FRAME THEN MAP_EVERY EXISTS_TAC[`c:num`;`x:source_class_ctor`;`rest:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\ih. source_fvarRange ih<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ih=0)ihs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RULE_IHS_BOUNDS THEN MAP_EVERY EXISTS_TAC[`recOf:num->kname option`;`us:klevel list`;`fvs:kexpr list`;`ws:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(found:num#source_class_slot)`;`x:source_class_ctor`;`fvs:kexpr list`;`rest:kexpr`;`ihs:kexpr list`]
    SOURCE_READY_RECURSIVE_BODY_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_NAMED_RULE_APPLY)))SOURCE_NAMED_RULE_APPLY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_READY_CALL_ROWS_BOUNDS THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_ready_named_rule_values_theorems=["SOURCE_READY_NAMED_RULE_VALUES",SOURCE_READY_NAMED_RULE_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READY NAMED RULE VALUES VERIFIED] %s\n%!" name)source_ready_named_rule_values_theorems;;
