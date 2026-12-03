(* Exact successful major conversion either preserves its input or
   executes one of the three typed source branches with stored metadata. *)
open Con_leche;;
open Source_major_branches;;
open Source_resolution_major;;
let SOURCE_MAJOR_CONVERSION_RUN = prove
 (`!mode calls env d recName rules major out.
   source_majorToCtor mode calls env d recName rules major=INR out ==>
   out=major \/
   ?branch rl cvj cnP cnF tn tus former caps.
    rules=[rl] /\ Env_find env(rr_ctor rl)=SOME(CICtor cvj cnP cnF) /\
    getAppFn(source_piResult(cv_type cvj))=EConst tn tus /\
    Env_find env tn=SOME(CIIndAll former caps) /\
    (branch=SourceMajorEta ==> rr_eta rl) /\
    source_majorTyped mode calls env d branch rl cvj cnP tn former caps major=INR out`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM SOURCE_MAJOR_CONVERSION_REFERENCE;SOURCE_MAJOR_CONVERSION] THEN
  REPEAT(FIRST[COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"];
    source_resolution_major_cases_tac THEN ASM_REWRITE_TAC[injectivity "sum"]]) THEN
  DISCH_THEN(fun th -> fun (asl,w as g) ->
    let head,args=strip_comb(lhs(concl th)) in
    if is_const head && fst(dest_const head)="source_majorTyped" then
      let branch=List.nth args 4 and rl=List.nth args 5 and cvj=List.nth args 6
      and cnP=List.nth args 7 and tn=List.nth args 8 and former=List.nth args 9
      and caps=List.nth args 10 in
      let ctorlookup=vsubst[List.nth args 2,`env:kenv`;rl,`rl:rec_rule`]`Env_find env(rr_ctor rl)` in
      let formerhead=vsubst[cvj,`cvj:constant_val`]`getAppFn(source_piResult(cv_type cvj))` in
      let cnF=tryfind(fun(_,a)->
        let l,r=dest_eq(concl a)in
        if not(aconv l ctorlookup)then failwith "other lookup"else
        let h,rs=strip_comb(rand r)in
        if not(is_const h && fst(dest_const h)="CICtor" && length rs=3 &&
          aconv(hd rs)cvj && aconv(List.nth rs 1)cnP)then failwith "other constructor"else List.nth rs 2)asl in
      let tus=tryfind(fun(_,a)->
        let l,r=dest_eq(concl a)in
        if not(aconv l formerhead)then failwith "other head"else
        let h,rs=strip_comb r in
        if not(is_const h && fst(dest_const h)="EConst" && length rs=2)then failwith "other former"else List.nth rs 1)asl in
      (ASSUME_TAC th THEN DISJ2_TAC THEN
       MAP_EVERY EXISTS_TAC[branch;rl;cvj;cnP;cnF;tn;tus;former;caps] THEN
       ASM_REWRITE_TAC[distinctness "source_major_branch"] THEN
       ASM_MESON_TAC[])g
    else MESON_TAC[th]g));;
let source_major_conversion_execution_theorems=[
 "SOURCE_MAJOR_CONVERSION_RUN",SOURCE_MAJOR_CONVERSION_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR CONVERSION EXECUTION VERIFIED] %s\n%!" name)source_major_conversion_execution_theorems;;
