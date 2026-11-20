(* The exact executed Pi branch preserves the strengthened field
   induction result: actual accessibility, all-valuation smallness, and
   retained-output bound invariance. *)
open Con_leche;;
open Source_recursive_product_access;;
open Source_recursive_product_run;;
open Source_recursive_products;;
open Source_recursive_occurrence_slots;;
open Source_nested_pi_bound;;
open Source_nested_field_leaves;;
let SOURCE_NESTED_PRODUCT_CONCLUSION = prove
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
    source_nestedFieldConclusion S cval env phi ctx w prog(SUC d)(FST(SND qr))
      (source_closedOccurrence ctx prog(SUC d))(source_underBoth S cval env phi rel(source_readAt d A))) ==>
   source_nestedFieldConclusion S cval env phi ctx w prog d(FST(SND q))(source_closedOccurrence ctx prog d)rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`checkEnv:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
    `A:kexpr`;`B:kexpr`]SOURCE_NEST_POS_PRODUCT_READING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `qr:source_nest_kind#(kexpr#source_nest_state)`) THEN
  ASM_REWRITE_TAC[SOURCE_NESTED_FIELD_CONCLUSION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `B':(num->V)->V` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_constOn S cval env phi rel(source_readAt d A)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_CONSTANT_OFF_HOLES THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_fibresTypedOn S cval env phi rel(source_readAt d A)
    (source_readAt(SUC d)(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state)))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_FIBRES_ON THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NESTED_FIELD_CONCLUSION] THEN CONJ_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FIELD_PT_PI THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `source_piBound S cval env phi w(source_readAt d A)B'` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FIELD_ACC_PI THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CLOSED_OCCURRENCE_SHIFT];ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_PI_BOUND_SMALL_ALL THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state))))<=SUC d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))=
    source_readAt d(EForall A(source_abstract1 d 0(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state))))))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_READ_ABSTRACT_PI];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;
   `FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
   `EForall A(source_abstract1 d 0(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state)))))`;
   `source_piBound S cval env phi w(source_readAt d A)B'`]SOURCE_NESTED_BOUND_READING) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SOURCE_READ_ABSTRACT_PI];ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_NESTED_BOUND_INVARIANT_PI THEN
  EXISTS_TAC `FST(SND(qr:source_nest_kind#(kexpr#source_nest_state)))` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_READ_AT;ONE] THEN MATCH_MP_TAC SOURCE_CLOSE_ABSTRACT THEN
  ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]);;
let source_nested_product_conclusion_theorems=[
 "SOURCE_NESTED_PRODUCT_CONCLUSION",SOURCE_NESTED_PRODUCT_CONCLUSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRODUCT CONCLUSION VERIFIED] %s\n%!" name)source_nested_product_conclusion_theorems;;
