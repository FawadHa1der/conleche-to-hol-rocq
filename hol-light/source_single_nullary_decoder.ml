(* A family with one nullary constructor has a unique concrete decoder,
   including proposition-valued payloads. No nonpoint premise is needed. *)
open Con_leche;;
open Source_stored_lfp_access;;
open Source_stored_lfp_data;;
open Source_ctor_access;;
open Source_hole_spines;;
open Source_ctor_eta_shape;;
open Source_class_graph;;
open Source_class_union;;
let SOURCE_SINGLE_NULLARY_CARRIER_DECODE = prove
 (`!S D phi params m idx v.
   SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi params /\
   m<source_lfpWidth D /\ source_lfpFields D m=[[]] /\
   st_mem S idx(source_lfpIndexSpace S D phi params m) /\
   st_mem S v(st_app S(source_lfpCarrier S D phi params m)idx) ==>
   source_lfpFit S D phi params(source_lfpCarrier S D phi params)m idx 0 [] /\
   v=source_lfpInjection D phi m 0 []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`params:num->V`;
    `m:num`;`idx:V`;`v:V`]SOURCE_LFP_CORE_CARRIER_CASE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(fun th->MP_TAC(MATCH_MP(fst(EQ_IMP_RULE th))
    (ASSUME `st_mem S v(st_app S(source_lfpCarrier S D phi params m)idx)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(REWRITE_RULE[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT]
    (ASSUME `source_lfpFit S D phi params(source_lfpCarrier S D phi params)m idx j xs`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `j=0 /\ fs:kexpr list=[]` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SINGLE_FIELD_INDEX THEN
    ACCEPT_TAC(REWRITE_RULE[ASSUME `source_lfpFields D m=[[]]`]
      (ASSUME `source_nthOption(source_lfpFields D m)j=SOME fs`));ALL_TAC] THEN
  SUBGOAL_THEN `xs:V list=[]` ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[ASSUME `fs:kexpr list=[]`;SOURCE_SPINE_FIT]
     (ASSUME `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
      (source_lfpFrame S D phi params(source_lfpCarrier S D phi params))fs xs`));ASM_MESON_TAC[]]);;
let SOURCE_SINGLE_NULLARY_CLASS_DECODED = prove
 (`!S count data levels params member c idx v.
   SetTheory S /\ c<count /\ source_lfpCore S(data c) /\
   source_lfpParamSat S(data c)(levels c)(params c) /\ member c<source_lfpWidth(data c) /\
   source_lfpFields(data c)(member c)=[[]] /\
   st_mem S idx(source_classIndexSpace S data levels params member c) /\
   st_mem S v(st_app S(source_classCarrier S data levels params member c)idx) ==>
   source_classDecoded S count data levels params member(c_unionTagged(st_core S)c idx v)(c,(0,[]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`(data:num->source_lfp_datum)c`;`(levels:num->kname->num)c`;
    `(params:num->num->V)c`;`(member:num->num)c`;`idx:V`;`v:V`]SOURCE_SINGLE_NULLARY_CARRIER_DECODE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CLASS_INDEX_SPACE;SOURCE_CLASS_CARRIER];STRIP_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CLASS_DECODED_TAG;SOURCE_CLASS_FIT;LENGTH;LT_0]);;
let source_single_nullary_decoder_theorems=[
 "SOURCE_SINGLE_NULLARY_CARRIER_DECODE",SOURCE_SINGLE_NULLARY_CARRIER_DECODE;
 "SOURCE_SINGLE_NULLARY_CLASS_DECODED",SOURCE_SINGLE_NULLARY_CLASS_DECODED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SINGLE NULLARY DECODER VERIFIED] %s\n%!" name)source_single_nullary_decoder_theorems;;
