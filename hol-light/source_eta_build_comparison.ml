(* The stronger eta construction invariant also discharges the existing
   comparison-based eta service, including weak proof-point comparisons. *)
open Con_leche;;
open Source_eta_build_family;;
open Source_eta_values;;
open Source_spine_slots_weak_equal;;
open Source_ctor_universe_values;;
open Source_projection_types;;
open Source_quick;;
open Source_rule_split;;
open Source_former_parameters;;
let SOURCE_ETA_BUILD_VALUES_COMPARISON = prove
 (`!S cval env. SetTheory S /\ source_etaBuildValues S cval env ==> source_etaValues S cval env`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_VALUES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun goal ->
    let family=MATCH_MP(SPECL[`tn:kname`;`former:constant_val`;`caps:ind_caps`]
      (REWRITE_RULE[SOURCE_ETA_BUILD_VALUES](ASSUME `source_etaBuildValues S cval env`)))
      (ASSUME `Env_find env tn=SOME(CIIndAll former caps)`) in
    let build=CONJUNCT2(MATCH_MP(REWRITE_RULE[SOURCE_ETA_BUILD_FAMILY]family)(ASSUME `caps_eta caps`)) in
    MP_TAC(SPECL[`phi:kname->num`;`vs:klevel list`;`ps:V list`;`major:V`]build)goal) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ASSUME `caps_etaCtor caps=c`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_projectionHead S cval env phi c us=source_projectionHead S cval env phi c vs` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`\i:num. st_pt S`;
      `c:kname`;`us:klevel list`;`CICtor ctor np nf`]INTERP_ECONST_SOME) THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`\i:num. st_pt S`;
      `c:kname`;`vs:klevel list`;`CICtor ctor np nf`]INTERP_ECONST_SOME) THEN
    ASM_REWRITE_TAC[toConstantVal] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SOURCE_EQUIV_SUBST_FUNCTION THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(source_weakEq S)xs
    (APPEND ps(MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields caps))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`rule_take(caps_etaParams caps)(xs:V list)`;`ps:V list`;
      `rule_drop(caps_etaParams caps)(xs:V list)`;`MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields caps))`;
      `source_weakEq S`]SOURCE_ALL2_APPEND) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SOURCE_RULE_TAKE;SOURCE_RULE_DROP;SOURCE_TAKE_DROP]];ALL_TAC] THEN
  SUBGOAL_THEN `xs:V list=APPEND ps(MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields caps)))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`xs:V list`;`S:st_ops`;`source_projectionHead S cval env phi c vs`;
      `APPEND ps(MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields caps)))`]SOURCE_SPINE_SLOTS_WEAK_EQUAL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];REWRITE_TAC[]];ASM_REWRITE_TAC[]]);;
let source_eta_build_comparison_theorems=[
 "SOURCE_ETA_BUILD_VALUES_COMPARISON",SOURCE_ETA_BUILD_VALUES_COMPARISON];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ETA BUILD COMPARISON VERIFIED] %s\n%!" name)source_eta_build_comparison_theorems;;
