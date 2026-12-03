(* Stored positive-level carriers consist of concrete constructor tags,
   which cannot be the proof point. This uses no tuple decoding law. *)
open Con_leche;;
open Set_theory_core;;
open Set_model_taggedsum;;
open Source_ctor_sums;;
open Source_stored_injection_law;;
open Source_stored_lfp_access;;
open Source_stored_lfp_data;;
let SOURCE_STORED_POSITIVE_INJECTION_NONPOINT = prove
 (`!S D phi m j xs. SetTheory S /\ source_lfpInjectionLaw S D /\ ~(source_lfpLevel D phi=0) ==>
   ~(source_lfpInjection D phi m j xs=st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`phi:kname->num`;`m:num`;`j:num`;`xs:V list`]
    (REWRITE_RULE[SOURCE_LFP_INJECTION_LAW](ASSUME `source_lfpInjectionLaw S D`))) THEN
  ASM_REWRITE_TAC[SOURCE_INJECTION] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[c_inj;st_pt] THEN ASM_MESON_TAC[C_PT_NE_KPAIR;SET_THEORY]);;
let SOURCE_STORED_CARRIER_NONPOINT = prove
 (`!S D phi params m idx v.
   SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi params /\
   source_lfpInjectionLaw S D /\ m<source_lfpWidth D /\ ~(source_lfpLevel D phi=0) /\
   st_mem S idx(source_lfpIndexSpace S D phi params m) /\
   st_mem S v(st_app S(source_lfpCarrier S D phi params m)idx) ==> ~(v=st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`params:num->V`;
    `m:num`;`idx:V`;`v:V`]SOURCE_LFP_CORE_CARRIER_CASE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(fun th->MP_TAC(MATCH_MP(fst(EQ_IMP_RULE th))
    (ASSUME `st_mem S v(st_app S(source_lfpCarrier S D phi params m)idx)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[ASSUME `v=source_lfpInjection D phi m j xs`] THEN
  MATCH_MP_TAC SOURCE_STORED_POSITIVE_INJECTION_NONPOINT THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_stored_carrier_nonpoint_theorems=[
 "SOURCE_STORED_POSITIVE_INJECTION_NONPOINT",SOURCE_STORED_POSITIVE_INJECTION_NONPOINT;
 "SOURCE_STORED_CARRIER_NONPOINT",SOURCE_STORED_CARRIER_NONPOINT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CARRIER NONPOINT VERIFIED] %s\n%!" name)source_stored_carrier_nonpoint_theorems;;
