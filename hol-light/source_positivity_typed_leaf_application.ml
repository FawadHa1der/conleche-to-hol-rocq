(* Actual recursive-call arguments fit at every admissible candidate
   because the executed product domains contain no recursive holes. *)
open Con_leche;;
open Source_positivity_opened_path_typing;;
open Source_positivity_opened_path;;
open Source_positivity_path_arguments;;
open Source_hole_telescope;;
open Source_hole_spines;;
open Source_constructor_reading_parts;;
let SOURCE_POS_PATH_ARGUMENT_FIT = prove
 (`!S cval env phi ctx prog d nf k leaf rho candidate xs.
   source_posScopedPath ctx prog d nf(d+k)leaf /\ source_hiAt ctx(LENGTH prog)<=d /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho candidate /\
   source_spineFit S cval env phi rho(source_readCtorFields d k nf)xs ==>
   source_spineFit S cval env phi candidate(source_readCtorFields d k nf)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`d+k`;`leaf:kexpr`]
   SOURCE_POS_PATH_ARGUMENT_READING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(tele:kexpr list)=k` ASSUME_TAC THENL [ASM_MESON_TAC[EQ_ADD_LCANCEL];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields d k nf=tele` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`d:num`;`k:num`;`nf:kexpr`;`tele:kexpr list`;`source_readAt(d+k)leaf`]SOURCE_READ_CTOR_EXACT) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(ISPECL[`tele:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))`]
   SOURCE_SPINE_FIT_MONO) THEN ANTS_TAC THENL
   [MATCH_MP_TAC SOURCE_TELE_NO_HOLES_MONO THEN
    EXISTS_TAC `source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))` THEN
    ASM_REWRITE_TAC[SOURCE_AGREES_OFF];
    DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`candidate:num->V`;`xs:V list`]) THEN ASM_MESON_TAC[]]);;
let SOURCE_POS_OPENED_PATH_TYPED_APPLICATION = prove
 (`!S cval env phi r ctx prog d e nf k leaf rho candidate value xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posOpenedPath r env ctx prog d e nf k leaf /\ source_hiAt ctx(LENGTH prog)<=d /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho candidate /\
   source_spineFit S cval env phi rho(source_readCtorFields d k nf)xs /\
   source_framedTypeAt S cval env phi candidate d e /\
   st_mem S value(interp S cval env(source_readAt d nf)phi candidate) ==>
   source_framedTypeAt S cval env phi(source_consValues xs candidate)(d+k)leaf /\
   st_mem S(spine_apps S value xs)(interp S cval env(source_readAt(d+k)leaf)phi(source_consValues xs candidate))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posScopedPath ctx prog d nf(d+k)leaf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_OPENED_PATH_SCOPED];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `d:num`;`e:kexpr`;`nf:kexpr`;`k:num`;`leaf:kexpr`]SOURCE_POS_OPENED_PATH_FRAMED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_POS_PATH_ARGUMENT_FIT THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`leaf:kexpr`;`rho:num->V`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_POS_PATH_CANDIDATE_APPLICATION THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`k:num`;`rho:num->V`] THEN ASM_REWRITE_TAC[]]);;
let source_positivity_typed_leaf_application_theorems=[
 "SOURCE_POS_PATH_ARGUMENT_FIT",SOURCE_POS_PATH_ARGUMENT_FIT;
 "SOURCE_POS_OPENED_PATH_TYPED_APPLICATION",SOURCE_POS_OPENED_PATH_TYPED_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY TYPED LEAF APPLICATION VERIFIED] %s\n%!" name)source_positivity_typed_leaf_application_theorems;;
