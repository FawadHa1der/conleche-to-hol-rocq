(* A nonpoint constructor's fields determine its exact caller decoder,
   even when its executed universe arguments differ from the caller's.
   Both values use the persistent, explicitly stored injection law. *)
open Con_leche;;
open Source_ctor_sums;;
open Source_stored_injection_law;;
open Source_stored_lfp_access;;
open Source_stored_lfp_data;;
open Source_class_graph;;
open Source_class_union;;
let SOURCE_STORED_INJECTION_NONPOINT_LEVEL = prove
 (`!S D phi m j xs. source_lfpInjectionLaw S D /\
   ~(source_lfpInjection D phi m j xs=st_pt S) ==> ~(source_lfpLevel D phi=0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_INJECTION_LAW] THEN STRIP_TAC THEN
  DISCH_TAC THEN UNDISCH_TAC `~(source_lfpInjection D phi m j xs=st_pt S)` THEN
  ASM_REWRITE_TAC[SOURCE_INJECTION]);;
let SOURCE_NONPOINT_INJECTION_CARRIER_FIT = prove
 (`!S D phi psi params m idx v j xs.
   SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi params /\
   source_lfpInjectionLaw S D /\ m<source_lfpWidth D /\
   st_mem S idx(source_lfpIndexSpace S D phi params m) /\
   st_mem S v(st_app S(source_lfpCarrier S D phi params m)idx) /\
   ~(v=st_pt S) /\ v=source_lfpInjection D psi m j xs ==>
   source_lfpFit S D phi params(source_lfpCarrier S D phi params)m idx j xs /\
   v=source_lfpInjection D phi m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`params:num->V`;
    `m:num`;`idx:V`;`v:V`]SOURCE_LFP_CORE_CARRIER_CASE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(fun th->MP_TAC(MATCH_MP(fst(EQ_IMP_RULE th))
    (ASSUME `st_mem S v(st_app S(source_lfpCarrier S D phi params m)idx)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num`(X_CHOOSE_THEN `ys:V list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(source_lfpLevel D phi=0) /\ ~(source_lfpLevel D psi=0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_STORED_INJECTION_NONPOINT_LEVEL THENL
     [MAP_EVERY EXISTS_TAC[`S:st_ops`;`m:num`;`j':num`;`ys:V list`];
      MAP_EVERY EXISTS_TAC[`S:st_ops`;`m:num`;`j:num`;`xs:V list`]] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpInjection D psi m j xs=source_lfpInjection D phi m j xs` ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpInjectionLaw S D` THEN REWRITE_TAC[SOURCE_LFP_INJECTION_LAW] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_INJECTION];ALL_TAC] THEN
  SUBGOAL_THEN `j:num=j' /\ xs:V list=ys` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_INJECTION_INJECTIVE THEN MAP_EVERY EXISTS_TAC
     [`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`m:num`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]]);;
let SOURCE_NONPOINT_INJECTION_CLASS_DECODED = prove
 (`!S count data levels params member c psi idx v j xs.
   SetTheory S /\ c<count /\ source_lfpCore S(data c) /\
   source_lfpParamSat S(data c)(levels c)(params c) /\ source_lfpInjectionLaw S(data c) /\
   member c<source_lfpWidth(data c) /\
   st_mem S idx(source_classIndexSpace S data levels params member c) /\
   st_mem S v(st_app S(source_classCarrier S data levels params member c)idx) /\
   ~(v=st_pt S) /\ v=source_lfpInjection(data c)psi(member c)j xs ==>
   source_classDecoded S count data levels params member(c_unionTagged(st_core S)c idx v)(c,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`(data:num->source_lfp_datum)c`;`(levels:num->kname->num)c`;
    `psi:kname->num`;`(params:num->num->V)c`;`(member:num->num)c`;`idx:V`;`v:V`;`j:num`;`xs:V list`]
    SOURCE_NONPOINT_INJECTION_CARRIER_FIT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CLASS_INDEX_SPACE;SOURCE_CLASS_CARRIER];STRIP_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CLASS_DECODED_TAG] THEN
  SUBGOAL_THEN `source_classFit S (data:num->source_lfp_datum) levels params member (c:num) idx j xs` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CLASS_FIT];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_FIT_BOUND THEN MAP_EVERY EXISTS_TAC
      [`S:st_ops`;`levels:num->kname->num`;`params:num->num->V`;`idx:V`;`xs:V list`] THEN
    FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[]]);;
let source_nonpoint_injection_decoder_theorems=[
 "SOURCE_STORED_INJECTION_NONPOINT_LEVEL",SOURCE_STORED_INJECTION_NONPOINT_LEVEL;
 "SOURCE_NONPOINT_INJECTION_CARRIER_FIT",SOURCE_NONPOINT_INJECTION_CARRIER_FIT;
 "SOURCE_NONPOINT_INJECTION_CLASS_DECODED",SOURCE_NONPOINT_INJECTION_CLASS_DECODED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NONPOINT INJECTION DECODER VERIFIED] %s\n%!" name)source_nonpoint_injection_decoder_theorems;;
