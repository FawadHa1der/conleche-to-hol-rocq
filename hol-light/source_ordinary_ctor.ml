(* The checked constructor return guard closes the result indices as well as
   its ordinary fields. All output bounds come from the actual field loop. *)
open Con_leche;;
open Source_syntax;;
open Source_nat_reduction;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_fields;;
open Source_nest_walk;;
open Source_hole_frames;;
open Source_hole_telescope;;
open Source_field_frames;;
let SOURCE_FRAME_APP_ARGS = prove
 (`!d e. source_frame d e ==> ALL(source_frame d)(getAppArgs e)`,
  MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP]);;
let SOURCE_FRAMED_RETURN_CLOSED = prove
 (`!d names lo hi e. source_frame d e /\ ALL(\a. ~source_nestOcc names lo hi a)(getAppArgs e) ==>
   ALL(source_noHoles(source_closedHoles d lo hi))(MAP(source_readAt d)(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_READ_RESULTS_NO_HOLES THEN
  EXISTS_TAC `names:kname list` THEN
  MP_TAC(SPECL[`d:num`;`e:kexpr`] SOURCE_FRAME_APP_ARGS) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL(\a. ~source_nestOcc names lo hi a)(getAppArgs e)` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]);;
let SOURCE_CHECKED_ORDINARY_CTOR_CLOSED = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st'.
   source_whnfFrames r env /\ source_frame(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   ALL source_kindOrdinary ks /\ source_hiAt ctx(LENGTH prog)<=base+j /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs body) ==>
   source_teleNoHoles(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))
    (source_readFields(base+j)nds) /\
   ALL(source_noHoles(source_afterHoles(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))
    (source_readFields(base+j)nds)))(MAP(source_readAt(base+j+n))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
      `base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;
      `body:kexpr`;`st':source_nest_state`] SOURCE_CHECKED_ORDINARY_FIELDS_CLOSED) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(base+j+n)body` ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
     `base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;
     `body:kexpr`;`st':source_nest_state`] SOURCE_NEST_FIELDS_FRAMES) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_AFTER_CLOSED_HOLES;SOURCE_READ_FIELDS_LENGTH] THEN
  MP_TAC(SPECL[`base+j+n`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
    `body:kexpr`] SOURCE_FRAMED_RETURN_CLOSED) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD_ASSOC]);;
let source_ordinary_ctor_theorems = [
 "SOURCE_FRAME_APP_ARGS",SOURCE_FRAME_APP_ARGS;
 "SOURCE_FRAMED_RETURN_CLOSED",SOURCE_FRAMED_RETURN_CLOSED;
 "SOURCE_CHECKED_ORDINARY_CTOR_CLOSED",SOURCE_CHECKED_ORDINARY_CTOR_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY CTOR VERIFIED] %s\n%!" name)source_ordinary_ctor_theorems;;
