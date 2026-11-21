(* The semantic recursion domain contains exactly the tagged carriers with
   fitted stored parameters. Actual calls prove this fit; no condition is
   imposed on unused classes in the generated table. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_class_graph;;
let SOURCE_FITTED_CLASS_UNION = new_definition
 `source_fittedClassUnion S count data levels params member=
   c_sep(st_core S)(source_classUnion S count data levels params member)
    (\u. ?c i x. c<count /\ source_lfpParamSat S(data c)(levels c)(params c) /\
      u=c_unionTagged(st_core S)c i x)`;;
let SOURCE_FITTED_CLASS_UNION_MEM = prove
 (`!S count data levels params member u. SetTheory S ==>
   (st_mem S u(source_fittedClassUnion S count data levels params member) <=>
    st_mem S u(source_classUnion S count data levels params member) /\
    ?c i x. c<count /\ source_lfpParamSat S(data c)(levels c)(params c) /\
     u=c_unionTagged(st_core S)c i x)`,
  SIMP_TAC[SOURCE_FITTED_CLASS_UNION;st_mem;C_MEM_SEP;GSYM SET_THEORY]);;
let SOURCE_FITTED_CLASS_UNION_SUBSET = prove
 (`!S count data levels params member. SetTheory S ==>
   c_subset(st_core S)(source_fittedClassUnion S count data levels params member)
    (source_classUnion S count data levels params member)`,
  SIMP_TAC[SOURCE_FITTED_CLASS_UNION;C_SEP_SUBSET;GSYM SET_THEORY]);;
let SOURCE_FITTED_CLASS_UNION_TAG = prove
 (`!S count data levels params member c i x. SetTheory S ==>
   (st_mem S(c_unionTagged(st_core S)c i x)(source_fittedClassUnion S count data levels params member) <=>
    st_mem S(c_unionTagged(st_core S)c i x)(source_classUnion S count data levels params member) /\
    c<count /\ source_lfpParamSat S(data c)(levels c)(params c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_FITTED_CLASS_UNION_MEM] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_UNION_TAGGED_INJ;GSYM SET_THEORY];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC[`c:num`;`i:V`;`x:V`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_FITTED_CLASS_UNION_MEMBER = prove
 (`!S count data levels params member c indices x.
   SetTheory S /\ c<count /\ source_lfpParamSat S(data c)(levels c)(params c) /\
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))
    (levels c)(params c)(source_lfpIndices(data c)(member c))indices /\
   st_mem S x(st_app S(source_classCarrier S data levels params member c)(source_classPoint S data levels member c indices)) ==>
   st_mem S(c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)x)
    (source_fittedClassUnion S count data levels params member)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_FITTED_CLASS_UNION_TAG] THEN
  MATCH_MP_TAC SOURCE_CLASS_UNION_MEMBER THEN ASM_REWRITE_TAC[]);;
let SOURCE_FITTED_CLASS_DECODED_COVER = prove
 (`!S count data levels params member u.
   SetTheory S /\ (!c. c<count ==> source_lfpCore S(data c) /\ member c<source_lfpWidth(data c)) /\
   st_mem S u(source_fittedClassUnion S count data levels params member) ==>
   ?e. source_classDecoded S count data levels params member u e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S u(source_classUnion S count data levels params member)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FITTED_CLASS_UNION_MEM];ALL_TAC] THEN
  UNDISCH_TAC `st_mem S u(source_classUnion S count data levels params member)` THEN
  ASM_SIMP_TAC[SOURCE_CLASS_UNION;st_mem;SOURCE_UNION_SET_MEMBER;GSYM SET_THEORY] THEN
  REWRITE_TAC[GSYM st_mem;GSYM st_app] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `i:V`(X_CHOOSE_THEN `x:V` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_lfpParamSat S(data(c:num))(levels c)(params c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FITTED_CLASS_UNION_TAG];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CLASS_CARRIER;SOURCE_CLASS_INDEX_SPACE]) THEN
  MP_TAC(SPECL[`S:st_ops`;`(data:num->source_lfp_datum)c`;`(levels:num->kname->num)c`;
    `(params:num->num->V)c`;`(member:num->num)c`;`i:V`;`x:V`]SOURCE_LFP_CORE_CARRIER_CASE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fields:V list` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(c:num),(j:num,fields:V list)` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_DECODED;FST;SND;SOURCE_CLASS_FIT;SOURCE_CLASS_INDEX_SPACE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_FIT_BOUND THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`levels:num->kname->num`;`params:num->num->V`;`i:V`;`fields:V list`] THEN
    ASM_REWRITE_TAC[SOURCE_CLASS_FIT];
    EXISTS_TAC `i:V` THEN ASM_REWRITE_TAC[]]);;
let source_fitted_class_union_theorems=[
 "SOURCE_FITTED_CLASS_UNION_MEM",SOURCE_FITTED_CLASS_UNION_MEM;
 "SOURCE_FITTED_CLASS_UNION_SUBSET",SOURCE_FITTED_CLASS_UNION_SUBSET;
 "SOURCE_FITTED_CLASS_UNION_TAG",SOURCE_FITTED_CLASS_UNION_TAG;
 "SOURCE_FITTED_CLASS_UNION_MEMBER",SOURCE_FITTED_CLASS_UNION_MEMBER;
 "SOURCE_FITTED_CLASS_DECODED_COVER",SOURCE_FITTED_CLASS_DECODED_COVER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CLASS UNION VERIFIED] %s\n%!" name)source_fitted_class_union_theorems;;
