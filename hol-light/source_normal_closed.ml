(* The normalized telescope stored by the actual constructor pass has the
   original type's interpretation and a graded reading. *)
open Con_leche;;
open Source_syntax;;
open Source_semantic_services;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_fields;;
open Source_nest_walk;;
open Source_hole_telescope;;
open Source_hole_values;;
open Source_positivity_frames;;
open Source_field_frames;;
open Source_telescope_read;;
open Source_type_context;;
open Source_normal_telescope;;
open Source_normal_grading;;
let SOURCE_NORMAL_CLOSED_SOUND = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   LENGTH nds=n /\ source_frame(base+j)(source_closeTelescope nds(base+j)body) /\
   source_gradedTy S cval env phi rho(source_readAt(base+j)(source_closeTelescope nds(base+j)body)) /\
   interp S cval env(source_readAt(base+j)cur)phi rho=
    interp S cval env(source_readAt(base+j)(source_closeTelescope nds(base+j)body))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames(base+j)nds /\ source_frame(base+j+n)body` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FIELDS_FRAMES THEN ASM_MESON_TAC[SOURCE_CALLS_WHNF_FRAMES;SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt(base+j)(source_closeTelescope nds(base+j)body)=
    source_mkPis(source_readFields(base+j)nds)(source_readAt(base+j+n)body)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`nds:kexpr list`;`base+j`;`body:kexpr`] SOURCE_READ_CLOSE_TELESCOPE) THEN
    ASM_REWRITE_TAC[ADD_ASSOC] THEN ASM_MESON_TAC[ADD_ASSOC];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ADD_ASSOC];
    MATCH_MP_TAC SOURCE_NORMAL_TELESCOPE_GRADED THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;
      `cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
      `st':source_nest_state`;`rho:num->V`] SOURCE_NORMAL_TELESCOPE_READING) THEN
    ASM_REWRITE_TAC[SOURCE_PI_FIELDS_READING]]);;
let source_normal_closed_theorems = ["SOURCE_NORMAL_CLOSED_SOUND",SOURCE_NORMAL_CLOSED_SOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL CLOSED VERIFIED] %s\n%!" name)source_normal_closed_theorems;;
