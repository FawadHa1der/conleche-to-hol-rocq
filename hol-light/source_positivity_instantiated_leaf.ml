(* The ordinary and product branches retain their exact executed outputs. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_recursive_product_run;;
let SOURCE_POS_INST_ORDINARY_RUN = prove
 (`!fuel r env ctx prog d kb e st q w.
   source_call_whnf r env d e=INR w /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q ==>
   SND(SND q)=st /\ source_posInstDeriv r env ctx(SourcePosField prog d kb e(FST q)(FST(SND q)))[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`w:kexpr`]SOURCE_NEST_POS_ORDINARY) THEN
  ASM_REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[FST;SND] THEN MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)0) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_POS_INST_PRODUCT_RUN = prove
 (`!fuel r env ctx prog d kb e st q A B qr ts.
   source_call_whnf r env d e=INR(EForall A B) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(EForall A B) /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q /\
   source_nestPos r env ctx fuel prog(SUC d)(SUC kb)(source_inst1(EFVar d A)0 B)st=INR qr /\
   source_posInstDeriv r env ctx(SourcePosField prog(SUC d)(SUC kb)(source_inst1(EFVar d A)0 B)(FST qr)(FST(SND qr)))ts ==>
   SND(SND q)=SND(SND qr) /\ source_posInstDeriv r env ctx(SourcePosField prog d kb e(FST q)(FST(SND q)))ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
   `A:kexpr`;`B:kexpr`]SOURCE_NEST_POS_PRODUCT_RUN) THEN
  ASM_REWRITE_TAC[injectivity "sum"] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FST;SND] THEN MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)1) THEN
  EXISTS_TAC `B:kexpr` THEN ASM_MESON_TAC[]);;
let source_positivity_instantiated_leaf_theorems=[
 "SOURCE_POS_INST_ORDINARY_RUN",SOURCE_POS_INST_ORDINARY_RUN;
 "SOURCE_POS_INST_PRODUCT_RUN",SOURCE_POS_INST_PRODUCT_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED LEAF VERIFIED] %s\n%!" name)source_positivity_instantiated_leaf_theorems;;
