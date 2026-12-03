(* Exact eta preparation exposes the executed infer/whnf calls and every
   guard used to return the fabricated constructor expression. *)
open Con_leche;;
open Source_major_branches;;
open Source_inference;;
open Source_lambda;;
open Source_identity_unwrap;;
let SOURCE_MAJOR_ETA_TYPED_RUN = prove
 (`!mode calls env d rl cvj cnP tn former caps major out.
   source_majorTyped mode calls env d SourceMajorEta rl cvj cnP tn former caps major=INR out ==>
   out=major \/
   ?ty tm us. source_call_inferio calls env d major=INR ty /\
    source_call_whnf calls env d ty=INR tm /\
    getAppFn tm=EConst tn us /\ LENGTH(getAppArgs tm)=caps_etaParams caps /\
    LENGTH us=LENGTH(cv_lparams former) /\ source_capsNeverZero(cv_lparams former)us caps /\
    ~(MEM tn source_reservedBasisNames) /\ ~(MEM(caps_etaCtor caps)source_reservedBasisNames) /\
    source_towerSlotsAll env tn(caps_etaFields caps) /\
    source_scopeAllowed d(mkAppN(EConst(caps_etaCtor caps)us)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps)))major /\
    out=mkAppN(EConst(caps_etaCtor caps)us)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TYPED;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `tm:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REWRITE_TAC[SOURCE_MAJOR_AFTER] THEN
  (source_identity_match_case_tac THEN ASM_REWRITE_TAC[injectivity "sum"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;injectivity "sum"]) THEN
  ASM_MESON_TAC[]);;
let source_major_eta_execution_theorems=["SOURCE_MAJOR_ETA_TYPED_RUN",SOURCE_MAJOR_ETA_TYPED_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR ETA EXECUTION VERIFIED] %s\n%!" name)source_major_eta_execution_theorems;;
