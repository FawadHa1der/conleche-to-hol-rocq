(* Positivity normalization preserves source frames using the actual whnf
   callback claim. Ordinary closed readings then need no separately supplied
   output variable bounds. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_io_app;;
open Source_claims;;
open Source_semantic_services;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_walk;;
open Source_hole_closing;;
open Source_ordinary_walk;;
open Source_ordinary_read;;
open Source_positivity_output;;
let SOURCE_WHNF_FRAMES = new_definition
 `source_whnfFrames r env <=> !d e out. source_frame d e /\ source_call_whnf r env d e=INR out ==>
   source_frame d out`;;
let SOURCE_CALLS_WHNF_FRAMES = prove
 (`!S cval env phi r. source_callsSound S cval env phi r ==> source_whnfFrames r env`,
  REWRITE_TAC[SOURCE_CALLS_SOUND;SOURCE_WHNF_FRAMES;SOURCE_RED_CLAIM] THEN MESON_TAC[]);;
let SOURCE_NEST_POS_FRAME = prove
 (`!fuel r env ctx prog dep kb e st q. source_whnfFrames r env /\ source_frame dep e /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q ==> source_frame dep(FST(SND q))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
     SOURCE_NEST_POS_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_WHNF_FRAMES];
    ALL_TAC] THEN
  SUBGOAL_THEN `source_frame dep(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame dep(EForall A B)`)) THEN
  SUBGOAL_THEN `source_frame(SUC dep)(source_inst1(EFVar dep A)0 B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(SUC dep)(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;
     `qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FRAME_INFERRED_PI THEN ASM_REWRITE_TAC[]);;
let SOURCE_FRAMED_ORDINARY_READ = prove
 (`!fuel r env ctx prog dep kb e st ty st'. source_whnfFrames r env /\ source_frame dep e /\
   source_nestPos r env ctx fuel prog dep kb e st=INR(SourceOrdinary,(ty,st')) ==>
   source_noHoles(source_closedHoles dep(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))(source_readAt dep ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`(SourceOrdinary,(ty:kexpr,st':source_nest_state))`]
    SOURCE_NEST_POS_FRAME) THEN ASM_REWRITE_TAC[FST;SND] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`ty:kexpr`;`st':source_nest_state`]
    SOURCE_ORDINARY_READ_NO_HOLES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]);;
let SOURCE_SOUND_ORDINARY_READ = prove
 (`!S cval env phi r fuel ctx prog dep kb e st ty st'. source_callsSound S cval env phi r /\ source_frame dep e /\
   source_nestPos r env ctx fuel prog dep kb e st=INR(SourceOrdinary,(ty,st')) ==>
   source_noHoles(source_closedHoles dep(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))(source_readAt dep ty)`,
  MESON_TAC[SOURCE_CALLS_WHNF_FRAMES;SOURCE_FRAMED_ORDINARY_READ]);;
let source_positivity_frames_theorems = [
 "SOURCE_CALLS_WHNF_FRAMES",SOURCE_CALLS_WHNF_FRAMES;
 "SOURCE_NEST_POS_FRAME",SOURCE_NEST_POS_FRAME;
 "SOURCE_FRAMED_ORDINARY_READ",SOURCE_FRAMED_ORDINARY_READ;
 "SOURCE_SOUND_ORDINARY_READ",SOURCE_SOUND_ORDINARY_READ];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE POSITIVITY FRAMES VERIFIED] %s\n%!" name)source_positivity_frames_theorems;;
