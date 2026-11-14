(* Product accessibility follows the executed opening/reabstraction branch.
   Grading is required only for the retained normalized output in its frozen
   model; no soundness of the actual checker in that prior model is assumed. *)
open Con_leche;;
open Source_recursive_products;;
open Source_recursive_occurrence_slots;;
open Source_recursive_product_run;;
let SOURCE_GRADED_FIBRES_ON = prove
 (`!S cval env phi rel A B.
   (!rho rho'. rel rho rho' ==> GradedDenoted S cval env(EForall A B)phi rho /\
     GradedDenoted S cval env(EForall A B)phi rho') ==>
   source_fibresTypedOn S cval env phi rel A B`,
  REWRITE_TAC[SOURCE_FIBRES_TYPED_ON;GradedDenoted] THEN MESON_TAC[]);;
let SOURCE_RETAINED_BINDER_AGREEMENT = prove
 (`!S cval env phi rel ctx prog d A. source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))) ==>
   source_agreesOff(source_underBoth S cval env phi rel A)
     (source_closedHoles(SUC d)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_CLOSED_HOLES_SHIFT] THEN
  REWRITE_TAC[SOURCE_AGREES_OFF;SOURCE_UNDER_BOTH] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_AGREE_OFF_PUSH THEN
  ASM_MESON_TAC[SOURCE_AGREES_OFF]);;
let SOURCE_RETAINED_BINDER_PT_FREE = prove
 (`!S cval env phi rel ctx prog d A. source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
   source_occPtFree S(source_closedOccurrence ctx prog d)rel ==>
   source_occPtFree S(source_closedOccurrence ctx prog(SUC d))(source_underBoth S cval env phi rel A)`,
  SIMP_TAC[SOURCE_CLOSED_OCCURRENCE_SHIFT;SOURCE_OCC_PT_FREE_UNDER]);;
let SOURCE_RETAINED_PRODUCT_ACCESS = prove
 (`!S cval env phi rel w checkEnv r fuel ctx prog d kb e st q A B.
   SetTheory S /\ source_whnfFrames r checkEnv /\ source_frame d e /\
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))) /\
   source_call_whnf r checkEnv d e=INR(EForall A B) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(EForall A B) /\
   source_nestPos r checkEnv ctx(SUC fuel)prog d kb e st=INR q /\
   (!rho rho'. rel rho rho' ==> GradedDenoted S cval env(source_readAt d(FST(SND q)))phi rho /\
     GradedDenoted S cval env(source_readAt d(FST(SND q)))phi rho') /\
   (!qr. source_nestPos r checkEnv ctx fuel prog(SUC d)(SUC kb)(source_inst1(EFVar d A)0 B)st=INR qr ==>
    ?bound. source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog(SUC d))
      (source_underBoth S cval env phi rel(source_readAt d A))bound(source_readAt(SUC d)(FST(SND qr))) /\
     source_fieldSize S w(source_underBoth S cval env phi rel(source_readAt d A))bound /\
     (~(w=0) ==> source_fieldPt S cval env phi(source_underBoth S cval env phi rel(source_readAt d A))
       (source_readAt(SUC d)(FST(SND qr))))) ==>
   ?bound. source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog d)rel bound(source_readAt d(FST(SND q))) /\
     source_fieldSize S w rel bound /\
     (~(w=0) ==> source_fieldPt S cval env phi rel(source_readAt d(FST(SND q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`checkEnv:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
    `A:kexpr`;`B:kexpr`]SOURCE_NEST_POS_PRODUCT_READING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `qr:source_nest_kind#(kexpr#source_nest_state)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `bound:(num->V)->V` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_constOn S cval env phi rel(source_readAt d A)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_CONSTANT_OFF_HOLES THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_fibresTypedOn S cval env phi rel(source_readAt d A)
    (source_readAt(SUC d)(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state)))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_FIBRES_ON THEN ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `source_piBound S cval env phi w(source_readAt d A)bound` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_ACC_PI THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CLOSED_OCCURRENCE_SHIFT];
    MATCH_MP_TAC SOURCE_FIELD_SIZE_PI THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC SOURCE_FIELD_PT_PI THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_recursive_product_access_theorems = [
 "SOURCE_GRADED_FIBRES_ON",SOURCE_GRADED_FIBRES_ON;
 "SOURCE_RETAINED_BINDER_AGREEMENT",SOURCE_RETAINED_BINDER_AGREEMENT;
 "SOURCE_RETAINED_BINDER_PT_FREE",SOURCE_RETAINED_BINDER_PT_FREE;
 "SOURCE_RETAINED_PRODUCT_ACCESS",SOURCE_RETAINED_PRODUCT_ACCESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE PRODUCT ACCESS VERIFIED] %s\n%!" name)source_recursive_product_access_theorems;;
