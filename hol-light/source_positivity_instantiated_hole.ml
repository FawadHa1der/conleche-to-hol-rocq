(* Preserve the exact hole kind, guards and unchanged state of a successful
   executed recursive leaf; its positivity forest is empty. *)
open Con_leche;;
open Source_recursive_hole_run;;
open Source_positivity_instantiated_derivation;;
let SOURCE_POS_INST_HOLE_KIND_RUN = prove
 (`!fuel r env ctx prog dep kb e st q w i ty.
   source_call_whnf r env dep e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   getAppFn w=EFVar i ty /\
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==>
   q=((if i<source_hiAt ctx 0 then(if kb=0 then SourceRecursive(i-source_ctxNumParams ctx)
      else SourceReflexive(i-source_ctxNumParams ctx))else SourceInProgress),(w,st)) /\ ?h.
    source_nestHoleAt ctx prog i=SOME h /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs w) /\
    LENGTH(getAppArgs w)+LENGTH(source_keyArgs(source_holeKey h))=
      source_nestArity ctx(source_keyName(source_holeKey h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT_TCL STRIP_THM_THEN SUBST_ALL_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[getAppFn;injectivity "kexpr";distinctness "kexpr"]) THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN
  TRY(FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q` THEN
  REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INR] THEN
  ASM_REWRITE_TAC[getAppFn;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    injectivity "sum";PAIR_EQ;FST;SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:source_nest_hole`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `unused:bool` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FST;SND]);;
let SOURCE_POS_INST_HOLE_RUN = prove
 (`!fuel r env ctx prog dep kb e st q w i ty.
   source_call_whnf r env dep e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   getAppFn w=EFVar i ty /\
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==>
   SND(SND q)=st /\ source_posInstDeriv r env ctx(SourcePosField prog dep kb e(FST q)(FST(SND q)))[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;
   `q:source_nest_kind#(kexpr#source_nest_state)`;`w:kexpr`;`i:num`;`ty:kexpr`]SOURCE_POS_INST_HOLE_KIND_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC(X_CHOOSE_TAC `h:source_nest_hole`)) THEN
  REWRITE_TAC[FST;SND] THEN MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)2) THEN
  MAP_EVERY EXISTS_TAC[`ty:kexpr`;`h:source_nest_hole`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_instantiated_hole_theorems=[
 "SOURCE_POS_INST_HOLE_KIND_RUN",SOURCE_POS_INST_HOLE_KIND_RUN;
 "SOURCE_POS_INST_HOLE_RUN",SOURCE_POS_INST_HOLE_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED HOLE VERIFIED] %s\n%!" name)source_positivity_instantiated_hole_theorems;;
