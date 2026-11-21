(* The occurrence-specific telescope retains the actual return guard.
   Its result arguments therefore agree at related hole assignments. *)
open Con_leche;;
open Source_positivity_telescope_shape;;
open Source_open_field_frames;;
open Source_nested_result_agreement;;
let SOURCE_POS_TELE_RESULTS_CLOSED = prove
 (`!r env ctx prog base n j cur ks nds body ts.
   source_frame(base+j)cur /\
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   source_hiAt ctx(LENGTH prog)<=base+j /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs body) ==>
   ALL(source_noHoles(source_afterHoles(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))
    (source_readFields(base+j)nds)))(MAP(source_readAt(base+j+n))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `base:num`;`n:num`;`j:num`;`cur:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`]
    SOURCE_POS_TELE_SHAPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(base+j+n)body` ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`cur:kexpr`;`base+j`;`fvs:kexpr list`;`body:kexpr`]SOURCE_OPEN_FIELD_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_ASSOC] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_AFTER_CLOSED_HOLES;SOURCE_READ_FIELDS_LENGTH] THEN
  MP_TAC(SPECL[`base+j+n`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
   `body:kexpr`]SOURCE_FRAMED_RETURN_CLOSED) THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD_ASSOC]);;
let SOURCE_POS_TELE_RESULT_INDEX_AGREE = prove
 (`!S cval phi r env ctx prog base n j cur ks nds body ts rho rho' xs iw.
   source_frame(base+j)cur /\
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   source_hiAt ctx(LENGTH prog)<=base+j /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs body) /\
   source_agreeOff(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho rho' /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs ==>
   source_indexValue S cval env phi iw(source_consValues xs rho)
    (MAP(source_readAt(base+j+n))(getAppArgs body))=
   source_indexValue S cval env phi iw(source_consValues xs rho')
    (MAP(source_readAt(base+j+n))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEX_VALUE] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SOURCE_RESULT_ARGUMENTS_AGREE THEN
  MAP_EVERY EXISTS_TAC[`source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`;
   `source_readFields(base+j)nds`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_POS_TELE_RESULTS_CLOSED THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`cur:kexpr`;`ks:source_nest_kind list`;`ts:source_pos_tree list`] THEN
  ASM_REWRITE_TAC[]);;
let source_positivity_result_agreement_theorems=[
 "SOURCE_POS_TELE_RESULTS_CLOSED",SOURCE_POS_TELE_RESULTS_CLOSED;
 "SOURCE_POS_TELE_RESULT_INDEX_AGREE",SOURCE_POS_TELE_RESULT_INDEX_AGREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RESULT AGREEMENT VERIFIED] %s\n%!" name)source_positivity_result_agreement_theorems;;
