(* An occurrence carries semantic compatibility and the exact executed
   class comparison separately. Neither fact substitutes for the other. *)
open Con_leche;;
open Source_class_frame_compatibility;;
open Source_class_compatible_decode;;
open Source_graph_caller_tag;;
open Source_fitted_class_graph;;
let SOURCE_CHECKED_CLASS_TAG = new_definition
 `source_checkedClassTag S count data (levels:num->kname->num) params (member:num->num) r env p tys ctx prog us ds majors D phi frame m idx y u <=>
   ?c. source_classCompatible count data levels params member D phi frame m c /\
    source_targetClassMatch r env p tys(source_majorOpeners(majors c))(source_majorLevels(majors c))
     (source_majorArgs(majors c))us(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T /\
    u=c_unionTagged(st_core S)c idx y`;;
let SOURCE_CHECKED_CLASS_TAG_INDEX = prove
 (`!S count data levels params member r env p tys ctx prog us ds majors D phi frame m idx y u.
   SetTheory S /\ source_checkedClassTag S count data levels params member r env p tys ctx prog us ds majors D phi frame m idx y u ==>
   source_classCompatible count data levels params member D phi frame m(source_graphCallerTag S u) /\
   source_targetClassMatch r env p tys(source_majorOpeners(majors(source_graphCallerTag S u)))
    (source_majorLevels(majors(source_graphCallerTag S u)))(source_majorArgs(majors(source_graphCallerTag S u)))
    us(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T /\
   u=c_unionTagged(st_core S)(source_graphCallerTag S u)idx y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECKED_CLASS_TAG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_GRAPH_CALLER_TAG_TAGGED]);;
let SOURCE_CHECKED_CLASS_TAG_DECODE = prove
 (`!S env cval count data levels params member r compareEnv p tys ctx prog us ds majors D phi frame m n cv caps idx j xs u.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_lfpParamSat S D phi frame /\
   source_checkedClassTag S count data levels params member r compareEnv p tys ctx prog us ds majors D phi frame m idx
    (source_lfpInjection D phi m j xs)u /\
   st_mem S idx(source_lfpIndexSpace S D phi frame m) /\
   source_lfpFit S D phi frame(source_lfpCarrier S D phi frame)m idx j xs ==>
   st_mem S u(source_fittedClassUnion S count data levels params member) /\
   source_classDecoded S count data levels params member u(source_graphCallerTag S u,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkedClassTag S count data levels params member r compareEnv p tys ctx prog us ds majors D phi frame m idx
    (source_lfpInjection D phi m j xs)u` THEN REWRITE_TAC[SOURCE_CHECKED_CLASS_TAG] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[SOURCE_GRAPH_CALLER_TAG_TAGGED] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`count:num`;
    `data:num->source_lfp_datum`;`levels:num->kname->num`;`params:num->num->V`;`member:num->num`;
    `D:source_lfp_datum`;`phi:kname->num`;`frame:num->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `c:num`;`idx:V`;`j:num`;`xs:V list`]SOURCE_CLASS_COMPATIBLE_DECODE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_CHECKED_CLASS_TAG_PREDECESSOR = prove
 (`!S count data levels params member calls r env p tys ctx prog us ds majors D phi frame m idx y u j xs v.
   SetTheory S /\ source_checkedClassTag S count data levels params member r env p tys ctx prog us ds majors D phi frame m idx y u /\
   st_mem S v(source_fittedClassPredecessors S count data levels params member calls(source_graphCallerTag S u,(j,(xs:V list)))) ==>
   ?c. source_classCompatible count data levels params member D phi frame m c /\
    source_targetClassMatch r env p tys(source_majorOpeners(majors c))(source_majorLevels(majors c))
     (source_majorArgs(majors c))us(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T /\
    u=c_unionTagged(st_core S)c idx y /\
    st_mem S v(source_fittedClassUnion S count data levels params member) /\ calls c j xs v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2(LABEL_TAC "tag")(LABEL_TAC "pred"))) THEN
  REMOVE_THEN "tag"(MP_TAC o REWRITE_RULE[SOURCE_CHECKED_CLASS_TAG]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "pred" MP_TAC THEN
  SIMP_TAC[ASSUME `SetTheory S`;ASSUME `u=c_unionTagged(st_core S)c idx y`;
    SOURCE_FITTED_CLASS_PREDECESSORS_MEMBER;SOURCE_GRAPH_CALLER_TAG_TAGGED;FST;SND]);;
let source_checked_class_tag_theorems=[
 "SOURCE_CHECKED_CLASS_TAG_INDEX",SOURCE_CHECKED_CLASS_TAG_INDEX;
 "SOURCE_CHECKED_CLASS_TAG_DECODE",SOURCE_CHECKED_CLASS_TAG_DECODE;
 "SOURCE_CHECKED_CLASS_TAG_PREDECESSOR",SOURCE_CHECKED_CLASS_TAG_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CLASS TAG VERIFIED] %s\n%!" name)source_checked_class_tag_theorems;;
