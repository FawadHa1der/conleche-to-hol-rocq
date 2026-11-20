(* Concrete class decoding and predecessor sets for the generated graph.
   The predecessor set is the source's separation of its tagged universe
   by the generated call relation. Constructor data is the stored datum. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_class_union;;
open Source_stored_lfp_access;;
open Set_model_graphrec;;
let SOURCE_CLASS_FIT = new_definition
 `source_classFit S data levels params member c i j fields=
   source_lfpFit S(data c)(levels c)(params c)
    (source_lfpCarrier S(data c)(levels c)(params c))(member c)i j fields`;;
let SOURCE_CLASS_DECODED = new_definition
 `source_classDecoded S count data levels params member u e <=>
   FST e<count /\ FST(SND e)<LENGTH(source_lfpFields(data(FST e))(member(FST e))) /\
   ?i. st_mem S i(source_classIndexSpace S data levels params member(FST e)) /\
    source_classFit S data levels params member(FST e)i(FST(SND e))(SND(SND e)) /\
    u=c_unionTagged(st_core S)(FST e)i
      (source_lfpInjection(data(FST e))(levels(FST e))(member(FST e))(FST(SND e))(SND(SND e)))`;;
let SOURCE_CLASS_PREDECESSORS = new_definition
 `source_classPredecessors S count data levels params member calls e=
   c_sep(st_core S)(source_classUnion S count data levels params member)
    (calls(FST e)(FST(SND e))(SND(SND e)))`;;
let SOURCE_CLASS_FIT_BOUND = prove
 (`!S data levels params member c i j fields.
   source_classFit S data levels params member c i j fields ==>
   j<LENGTH(source_lfpFields(data c)(member c))`,
  REWRITE_TAC[SOURCE_CLASS_FIT;SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[]);;
let SOURCE_CLASS_DECODED_TAG = prove
 (`!S count data levels params member c i x d j fields. SetTheory S ==>
   (source_classDecoded S count data levels params member(c_unionTagged(st_core S)c i x)(d,(j,fields)) <=>
    c=d /\ d<count /\ j<LENGTH(source_lfpFields(data d)(member d)) /\
    st_mem S i(source_classIndexSpace S data levels params member d) /\
    source_classFit S data levels params member d i j fields /\
    x=source_lfpInjection(data d)(levels d)(member d)j fields)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CLASS_DECODED;FST;SND] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `i':V` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL[`st_core S`;`c:num`;`d:num`;`i:V`;`i':V`;`x:V`;
      `source_lfpInjection((data:num->source_lfp_datum)d)((levels:num->kname->num)d)((member:num->num)d)j fields`]SOURCE_UNION_TAGGED_INJ) THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `i:V` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CLASS_DECODED_COVER = prove
 (`!S count data levels params member u.
   SetTheory S /\
   (!c. c<count ==> source_lfpCore S(data c) /\ source_lfpParamSat S(data c)(levels c)(params c) /\
      member c<source_lfpWidth(data c)) /\
   st_mem S u(source_classUnion S count data levels params member) ==>
   ?e. source_classDecoded S count data levels params member u e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `st_mem S u(source_classUnion S count data levels params member)` THEN
  ASM_SIMP_TAC[SOURCE_CLASS_UNION;st_mem;SOURCE_UNION_SET_MEMBER;GSYM SET_THEORY] THEN
  REWRITE_TAC[GSYM st_mem;GSYM st_app] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `i:V`(X_CHOOSE_THEN `x:V` STRIP_ASSUME_TAC))) THEN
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
let SOURCE_CLASS_PREDECESSORS_MEMBER = prove
 (`!S count data levels params member calls e v. SetTheory S ==>
   (st_mem S v(source_classPredecessors S count data levels params member calls e) <=>
    st_mem S v(source_classUnion S count data levels params member) /\
    calls(FST e)(FST(SND e))(SND(SND e))v)`,
  SIMP_TAC[SOURCE_CLASS_PREDECESSORS;st_mem;C_MEM_SEP;GSYM SET_THEORY]);;
let SOURCE_CLASS_PREDECESSORS_SUBSET = prove
 (`!S count data levels params member calls e. SetTheory S ==>
   c_subset(st_core S)(source_classPredecessors S count data levels params member calls e)
    (source_classUnion S count data levels params member)`,
  REWRITE_TAC[SOURCE_CLASS_PREDECESSORS;SET_THEORY] THEN SIMP_TAC[C_SEP_SUBSET]);;
let SOURCE_CLASS_GRAPH_MONO = prove
 (`!S count data levels params member calls out bound step. SetTheory S ==>
   c_monoFamIn(st_core S)(st_tg S out)(source_classUnion S count data levels params member)
    (c_gStep(st_core S)out(source_classUnion S count data levels params member)
     (source_classDecoded S count data levels params member)
     (source_classPredecessors S count data levels params member calls)bound step)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[st_tg] THEN
  MATCH_MP_TAC C_GSTEP_MONO THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
  ASM_MESON_TAC[SOURCE_CLASS_PREDECESSORS_SUBSET]);;
let source_class_graph_theorems=[
 "SOURCE_CLASS_FIT_BOUND",SOURCE_CLASS_FIT_BOUND;
 "SOURCE_CLASS_DECODED_TAG",SOURCE_CLASS_DECODED_TAG;
 "SOURCE_CLASS_DECODED_COVER",SOURCE_CLASS_DECODED_COVER;
 "SOURCE_CLASS_PREDECESSORS_MEMBER",SOURCE_CLASS_PREDECESSORS_MEMBER;
 "SOURCE_CLASS_PREDECESSORS_SUBSET",SOURCE_CLASS_PREDECESSORS_SUBSET;
 "SOURCE_CLASS_GRAPH_MONO",SOURCE_CLASS_GRAPH_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS GRAPH VERIFIED] %s\n%!" name)source_class_graph_theorems;;
