(* The product branch retains its actual negative-domain check and the
   exact recursively opened codomain run and reconstructed output. *)
open Con_leche;;
open Source_nest_walk;;
open Source_positivity_frames;;
open Source_telescope_read;;
let SOURCE_NEST_POS_PRODUCT_RUN = prove
 (`!fuel r env ctx prog d kb e st q A B.
   source_call_whnf r env d e=INR(EForall A B) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(EForall A B) /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q ==>
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))A /\
   ?qr. source_nestPos r env ctx fuel prog(SUC d)(SUC kb)(source_inst1(EFVar d A)0 B)st=INR qr /\
    q=(FST qr,(EForall A(source_abstract1 d 0(FST(SND qr))),SND(SND qr)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q` THEN
  REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN ASM_REWRITE_TAC[SOURCE_BIND_INR] THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_NEST_POS_PRODUCT_READING = prove
 (`!fuel r env ctx prog d kb e st q A B.
   source_whnfFrames r env /\ source_frame d e /\
   source_call_whnf r env d e=INR(EForall A B) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(EForall A B) /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q ==>
   source_frame d A /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))A /\
   ?qr. source_nestPos r env ctx fuel prog(SUC d)(SUC kb)(source_inst1(EFVar d A)0 B)st=INR qr /\
    source_frame(SUC d)(FST(SND qr)) /\
    source_readAt d(FST(SND q))=EForall(source_readAt d A)(source_readAt(SUC d)(FST(SND qr)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
    `A:kexpr`;`B:kexpr`]SOURCE_NEST_POS_PRODUCT_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_frame d(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame d(EForall A B)`)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `qr:source_nest_kind#(kexpr#source_nest_state)` THEN
  SUBGOAL_THEN `source_frame(SUC d)(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_POS_FRAME THEN
    MAP_EVERY EXISTS_TAC[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `SUC kb`;`source_inst1(EFVar d A)0 B`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[FST;SND] THEN MATCH_MP_TAC SOURCE_READ_ABSTRACT_PI THEN
  ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]);;
let source_recursive_product_run_theorems = [
 "SOURCE_NEST_POS_PRODUCT_RUN",SOURCE_NEST_POS_PRODUCT_RUN;
 "SOURCE_NEST_POS_PRODUCT_READING",SOURCE_NEST_POS_PRODUCT_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE PRODUCT RUN VERIFIED] %s\n%!" name)source_recursive_product_run_theorems;;
