(* Exact tagged domain membership supplies fitted parameters and carrier
   membership at that same class/index/payload, including proof-valued
   indices. Compatibility transports only the parameter frame's base. *)
open Con_leche;;
open Source_fitted_class_union;;
open Source_class_union;;
open Source_union_rec;;
open Source_checked_class_tag;;
open Source_class_frame_compatibility;;
let SOURCE_FITTED_CLASS_TAG_PARTS = prove
 (`!S count data levels params member c idx y.
   SetTheory S /\ st_mem S(c_unionTagged(st_core S)c idx y)(source_fittedClassUnion S count data levels params member) ==>
   c<count /\ source_lfpParamSat S(data c)(levels c)((params:num->num->V)c) /\
   st_mem S idx(source_classIndexSpace S data levels params member c) /\
   st_mem S y(st_app S(source_classCarrier S data levels params member c)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(c_unionTagged(st_core S)c idx y)(source_classUnion S count data levels params member) /\
   c<count /\ source_lfpParamSat S(data c)(levels c)((params:num->num->V)c)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
     `params:num->num->V`;`member:num->num`;`c:num`;`idx:V`;`y:V`]SOURCE_FITTED_CLASS_UNION_TAG) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->MATCH_MP_TAC(fst(EQ_IMP_RULE th))) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_CLASS_UNION;st_mem]
   (ASSUME `st_mem S(c_unionTagged(st_core S)c idx y)(source_classUnion S count data levels params member)`)) THEN
  SIMP_TAC[ASSUME `SetTheory S`;SOURCE_UNION_SET_MEMBER;GSYM SET_THEORY;GSYM st_mem;GSYM st_app] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num`(X_CHOOSE_THEN `idx':V`(X_CHOOSE_THEN `y':V` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(c:num)=c' /\ (idx:V)=idx' /\ (y:V)=y'` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_UNION_TAGGED_INJ THEN EXISTS_TAC `st_core S` THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY];ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_CLASS_TAG_CARRIER = prove
 (`!S env cval count data levels params member r compareEnv p tys ctx prog us ds majors D phi frame m n cv caps idx y u.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_checkedClassTag S count data levels params member r compareEnv p tys ctx prog us ds majors D phi frame m idx y u /\
   st_mem S u(source_fittedClassUnion S count data levels params member) ==>
   source_lfpParamSat S D phi frame /\ st_mem S idx(source_lfpIndexSpace S D phi frame m) /\
   st_mem S y(st_app S(source_lfpCarrier S D phi frame m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkedClassTag S count data levels params member r compareEnv p tys ctx prog us ds majors D phi frame m idx y u` THEN
  REWRITE_TAC[SOURCE_CHECKED_CLASS_TAG] THEN DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`c:num`;`idx:V`;`y:V`]SOURCE_FITTED_CLASS_TAG_PARTS) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM(ASSUME `u=c_unionTagged(st_core S)c idx y`)] THEN FIRST_ASSUM ACCEPT_TAC];STRIP_TAC] THEN
  UNDISCH_TAC `source_classCompatible count data (levels:num->kname->num) params (member:num->num) D phi frame m c` THEN
  REWRITE_TAC[SOURCE_CLASS_COMPATIBLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpParamSat S D phi((params:num->num->V)c)` ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[ASSUME `(data:num->source_lfp_datum)c=D`;ASSUME `(levels:num->kname->num)c=phi`]
    (ASSUME `source_lfpParamSat S(data c)(levels c)((params:num->num->V)c)`));ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
    `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`(params:num->num->V)c`;`frame:num->V`]
    SOURCE_LFP_SAME_PARAMETERS_TRANSPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ACCEPT_TAC(REWRITE_RULE[SOURCE_CLASS_INDEX_SPACE;ASSUME `(data:num->source_lfp_datum)c=D`;
     ASSUME `(levels:num->kname->num)c=phi`;ASSUME `(member:num->num)c=m`;
     ASSUME `source_lfpIndexSpace S D phi((params:num->num->V)c)m=source_lfpIndexSpace S D phi frame m`]
      (ASSUME `st_mem S idx(source_classIndexSpace S data levels params member c)`));
    ACCEPT_TAC(REWRITE_RULE[SOURCE_CLASS_CARRIER;ASSUME `(data:num->source_lfp_datum)c=D`;
     ASSUME `(levels:num->kname->num)c=phi`;ASSUME `(member:num->num)c=m`;
     ASSUME `source_lfpCarrier S D phi((params:num->num->V)c)m=source_lfpCarrier S D phi frame m`]
      (ASSUME `st_mem S y(st_app S(source_classCarrier S data levels params member c)idx)`))]);;
let source_checked_class_carrier_theorems=[
 "SOURCE_FITTED_CLASS_TAG_PARTS",SOURCE_FITTED_CLASS_TAG_PARTS;
 "SOURCE_CHECKED_CLASS_TAG_CARRIER",SOURCE_CHECKED_CLASS_TAG_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CLASS CARRIER VERIFIED] %s\n%!" name)source_checked_class_carrier_theorems;;
