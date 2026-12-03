(* A compatible occurrence constructor yields the actual tagged graph
   input and its stored decoder. The full constructor fit is transported
   across the common parameter prefix, including recursive carrier holes. *)
open Con_leche;;
open Source_class_frame_compatibility;;
open Source_stored_carrier_base_fit;;
open Source_stored_lfp_state;;
open Source_stored_lfp_access;;
open Source_class_graph;;
open Source_class_union;;
open Source_fitted_class_union;;
open Source_union_rec;;
let SOURCE_LFP_SAME_PARAMETERS_FULL_FIT = prove
 (`!S D env cval m n cv caps phi first second idx j xs. SetTheory S /\
   source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_lfpSameParameters D first second /\ source_lfpParamSat S D phi first ==>
   (source_lfpFit S D phi first(source_lfpCarrier S D phi first)m idx j xs <=>
    source_lfpFit S D phi second(source_lfpCarrier S D phi second)m idx j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpSameParameters D first second` THEN REWRITE_TAC[SOURCE_LFP_SAME_PARAMETERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `values:V list`(X_CHOOSE_THEN `base:num->V`(X_CHOOSE_THEN `base':num->V` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`values:V list`;`phi:kname->num`;`base:num->V`;`base':num->V`;
   `idx:V`;`j:num`;`xs:V list`]SOURCE_LFP_CARRIER_BASE_FULL_FIT) THEN
  REWRITE_TAC[GSYM(ASSUME `first=source_consValues values base`);GSYM(ASSUME `second=source_consValues values base'`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_CLASS_COMPATIBLE_DECODE = prove
 (`!S env cval count data levels params member D phi frame m n cv caps c idx j xs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_lfpParamSat S D phi frame /\ source_classCompatible count data levels params member D phi frame m c /\
   st_mem S idx(source_lfpIndexSpace S D phi frame m) /\
   source_lfpFit S D phi frame(source_lfpCarrier S D phi frame)m idx j xs ==>
   st_mem S(c_unionTagged(st_core S)c idx(source_lfpInjection D phi m j xs))
    (source_fittedClassUnion S count data levels params member) /\
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)c idx(source_lfpInjection D phi m j xs))(c,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_classCompatible count data (levels:num->kname->num) params (member:num->num) D phi frame m c` THEN
  REWRITE_TAC[SOURCE_CLASS_COMPATIBLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpSameParameters D frame((params:num->num->V)c)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_SAME_PARAMETERS_SYM THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`frame:num->V`;`(params:num->num->V)c`]
   SOURCE_LFP_SAME_PARAMETERS_TRANSPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`frame:num->V`;`(params:num->num->V)c`;
   `idx:V`;`j:num`;`xs:V list`]SOURCE_LFP_SAME_PARAMETERS_FULL_FIT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th -> ASSUME_TAC(EQ_MP th
   (ASSUME `source_lfpFit S D phi frame(source_lfpCarrier S D phi frame)m idx j xs`)))] THEN
  SUBGOAL_THEN `source_classFit S data levels params member (c:num) idx j xs` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CLASS_FIT];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S idx(source_classIndexSpace S data levels params member c)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CLASS_INDEX_SPACE] THEN
    REWRITE_TAC[GSYM(ASSUME `source_lfpIndexSpace S D phi frame m=source_lfpIndexSpace S D phi((params:num->num->V)c)m`)] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `j<LENGTH(source_lfpFields((data:num->source_lfp_datum)c)((member:num->num)c))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_FIT_BOUND THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`levels:num->kname->num`;`params:num->num->V`;`idx:V`;`xs:V list`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCore S D /\ m<source_lfpWidth D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(source_lfpInjection D phi m j xs)(st_app S(source_lfpCarrier S D phi frame m)idx)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`frame:num->V`;`m:num`;`idx:V`;
     `source_lfpInjection D phi m j xs`]SOURCE_LFP_CORE_CARRIER_CASE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th -> MATCH_MP_TAC(snd(EQ_IMP_RULE th)))] THEN
    MAP_EVERY EXISTS_TAC[`j:num`;`xs:V list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_FITTED_CLASS_UNION_TAG] THEN
    REWRITE_TAC[SOURCE_CLASS_UNION;st_mem] THEN MATCH_MP_TAC SOURCE_UNION_TAGGED_MEMBER THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem;GSYM st_app] THEN
    ASM_REWRITE_TAC[SOURCE_CLASS_CARRIER] THEN
    REWRITE_TAC[GSYM(ASSUME `source_lfpCarrier S D phi frame m=source_lfpCarrier S D phi((params:num->num->V)c)m`)] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SOURCE_CLASS_DECODED;FST;SND] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;EXISTS_TAC `idx:V` THEN ASM_REWRITE_TAC[]]]);;
let source_class_compatible_decode_theorems=[
 "SOURCE_LFP_SAME_PARAMETERS_FULL_FIT",SOURCE_LFP_SAME_PARAMETERS_FULL_FIT;
 "SOURCE_CLASS_COMPATIBLE_DECODE",SOURCE_CLASS_COMPATIBLE_DECODE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS COMPATIBLE DECODE VERIFIED] %s\n%!" name)source_class_compatible_decode_theorems;;
