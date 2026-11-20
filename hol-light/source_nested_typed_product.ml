(* The actual Pi callback discharges output grading from source reduction,
   and transports all recursive input conditions to the annotated codomain. *)
open Con_leche;;
open Source_nested_typed_reduction;;
open Source_nested_telescope_context;;
open Source_recursive_product_run;;
open Source_nested_product_conclusion;;
open Source_field_frames;;
let SOURCE_NESTED_TYPED_PRODUCT = prove
 (`!S cval env phi rel w r fuel ctx prog d kb e st q A B P.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_frame d e /\ P st /\
   source_nestedRelationFrame S ctx w prog d rel /\ source_nestedTypedOn S cval env phi rel d e /\
   source_call_whnf r env d e=INR(EForall A B) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(EForall A B) /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q /\
   (!qr. P st /\ source_nestedRelationFrame S ctx w prog(SUC d)(source_underBoth S cval env phi rel(source_readAt d A)) /\
     source_nestedTypedOn S cval env phi(source_underBoth S cval env phi rel(source_readAt d A))(SUC d)(source_inst1(EFVar d A)0 B) /\
     source_nestPos r env ctx fuel prog(SUC d)(SUC kb)(source_inst1(EFVar d A)0 B)st=INR qr ==>
     P(SND(SND qr)) /\ source_nestedFieldConclusion S cval env phi ctx w prog(SUC d)(FST(SND qr))
      (source_closedOccurrence ctx prog(SUC d))(source_underBoth S cval env phi rel(source_readAt d A))) ==>
   P(SND(SND q)) /\ source_nestedFieldConclusion S cval env phi ctx w prog d(FST(SND q))(source_closedOccurrence ctx prog d)rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_whnfFrames r env` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_WHNF_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel d(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_TYPED_REDUCTION;SOURCE_CALLS_SOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedRelationFrame S ctx w prog(SUC d)(source_underBoth S cval env phi rel(source_readAt d A)) /\
    source_nestedTypedOn S cval env phi(source_underBoth S cval env phi rel(source_readAt d A))(SUC d)(source_inst1(EFVar d A)0 B)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SOURCE_NESTED_RELATION_UNDER;MATCH_MP_TAC SOURCE_NESTED_TYPED_OPEN] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel d(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NESTED_TYPED_RETAINED THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`ctx:source_nest_ctx`;`SUC fuel`;`prog:source_nest_hole list`;`kb:num`;`e:kexpr`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`kb:num`;
      `e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;`A:kexpr`;`B:kexpr`]SOURCE_NEST_POS_PRODUCT_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[FST;SND] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NESTED_PRODUCT_CONCLUSION THEN MAP_EVERY EXISTS_TAC
   [`env:kenv`;`r:source_calls`;`fuel:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`A:kexpr`;`B:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NESTED_RELATION_FRAME;SOURCE_NESTED_TYPED_ON;SOURCE_FRAMED_TYPE_AT_GRADE;SOURCE_GRADEDTY]);;
let source_nested_typed_product_theorems=["SOURCE_NESTED_TYPED_PRODUCT",SOURCE_NESTED_TYPED_PRODUCT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED TYPED PRODUCT VERIFIED] %s\n%!" name)source_nested_typed_product_theorems;;
