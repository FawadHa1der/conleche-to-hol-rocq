(* The executed return guard preserves the actual result arguments when
   the same fitted field values are used over related hole assignments. *)
open Con_leche;;
open Source_hole_spines;;
open Source_nonrecursive_fields;;
open Source_recursive_result_syntax;;
let SOURCE_RESULT_ARGUMENTS_AGREE = prove
 (`!S cval env phi p rho rho' fs es xs.
   source_agreeOff p rho rho' /\
   ALL(source_noHoles(source_afterHoles p fs))es /\
   source_spineFit S cval env phi rho fs xs ==>
   MAP(\e. interp S cval env e phi(source_consValues xs rho))es=
   MAP(\e. interp S cval env e phi(source_consValues xs rho'))es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CONST_MAP_READING THEN
  EXISTS_TAC `source_underTele S cval env phi(source_agreeOff p)fs` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ALL_NO_HOLES_CONST THEN
    EXISTS_TAC `source_afterHoles p fs` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_AGREES_OFF_TELE THEN REWRITE_TAC[SOURCE_AGREES_OFF];
    MATCH_MP_TAC SOURCE_UNDER_TELE_VALUES THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CHECKED_RESULT_ARGUMENTS_AGREE = prove
 (`!S cval phi n ctx r env fuel prog base j cur st ks nds body st' rho rho' xs.
   source_whnfFrames r env /\ source_frame(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_hiAt ctx(LENGTH prog)<=base+j /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs body) /\
   source_agreeOff(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho rho' /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs ==>
   MAP(\e. interp S cval env e phi(source_consValues xs rho))
    (MAP(source_readAt(base+j+n))(getAppArgs body))=
   MAP(\e. interp S cval env e phi(source_consValues xs rho'))
    (MAP(source_readAt(base+j+n))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RESULT_ARGUMENTS_AGREE THEN
  MAP_EVERY EXISTS_TAC
   [`source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`;
    `source_readFields(base+j)nds`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
   `prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]
    SOURCE_CHECKED_RECURSIVE_RESULTS_CLOSED) THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_RESULT_INDEX_AGREE = prove
 (`!S cval phi n ctx r env fuel prog base j cur st ks nds body st' rho rho' xs iw.
   source_whnfFrames r env /\ source_frame(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_hiAt ctx(LENGTH prog)<=base+j /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs body) /\
   source_agreeOff(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho rho' /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs ==>
   source_indexValue S cval env phi iw(source_consValues xs rho)
    (MAP(source_readAt(base+j+n))(getAppArgs body))=
   source_indexValue S cval env phi iw(source_consValues xs rho')
    (MAP(source_readAt(base+j+n))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEX_VALUE] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SOURCE_CHECKED_RESULT_ARGUMENTS_AGREE THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`fuel:num`;`prog:source_nest_hole list`;
    `cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`st':source_nest_state`] THEN
  ASM_REWRITE_TAC[]);;
let source_nested_result_agreement_theorems = [
 "SOURCE_RESULT_ARGUMENTS_AGREE",SOURCE_RESULT_ARGUMENTS_AGREE;
 "SOURCE_CHECKED_RESULT_ARGUMENTS_AGREE",SOURCE_CHECKED_RESULT_ARGUMENTS_AGREE;
 "SOURCE_CHECKED_RESULT_INDEX_AGREE",SOURCE_CHECKED_RESULT_INDEX_AGREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED RESULT AGREEMENT VERIFIED] %s\n%!" name)source_nested_result_agreement_theorems;;
