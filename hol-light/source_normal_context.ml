(* The stored normalized type retains the original satisfying annotation
   context. This is needed by the installer's actual post-normalization
   field-sort checks. *)
open Con_leche;;
open Source_syntax;;
open Source_context;;
open Source_iota_fit;;
open Source_semantic_services;;
open Source_type_context;;
open Source_normal_closed;;
open Source_normal_leaves;;
let SOURCE_FRAMED_TYPE_AT_SUB = prove
 (`!S cval env phi rho d e out. source_framedTypeAt S cval env phi rho d e /\
   source_frame d out /\ source_leavesSub out e /\
   source_gradedTy S cval env phi rho(source_readAt d out) ==>
   source_framedTypeAt S cval env phi rho d out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT;SOURCE_IOTA_GOOD] THEN
  STRIP_TAC THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_CTX_SUB;SOURCE_LEAVES_GR_SUB]);;
let SOURCE_NORMAL_CLOSED_CONTEXT = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   source_framedTypeAt S cval env phi rho(base+j)(source_closeTelescope nds(base+j)body)`,
  let args=[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;
    `cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(base+j)cur` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  MP_TAC(SPECL args SOURCE_NORMAL_CLOSED_LEAVES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL(args @ [`rho:num->V`])SOURCE_NORMAL_CLOSED_SOUND) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_SUB THEN EXISTS_TAC `cur:kexpr` THEN ASM_REWRITE_TAC[]);;
let source_normal_context_theorems = [
 "SOURCE_FRAMED_TYPE_AT_SUB",SOURCE_FRAMED_TYPE_AT_SUB;
 "SOURCE_NORMAL_CLOSED_CONTEXT",SOURCE_NORMAL_CLOSED_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL CONTEXT VERIFIED] %s\n%!" name)source_normal_context_theorems;;
