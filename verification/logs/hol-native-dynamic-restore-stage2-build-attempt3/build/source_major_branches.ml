(* Exact raw K, structure eta, and And rescue branches. These are a
   definitional factorization of source_majorToCtor, without extra tests. *)
open Con_leche;;
open Source_major;;
let source_major_branch_INDUCT,source_major_branch_RECURSION = define_type
 "source_major_branch = SourceMajorK | SourceMajorEta | SourceMajorAnd";;
let SOURCE_MAJOR_AFTER = new_definition
 `source_majorAfter mode r env d branch rl cvj cnP tn cvT caps major tm = match branch with
  SourceMajorK -> (match getAppFn tm with EConst tn' us ->
    if tn'=tn /\ LENGTH(cv_lparams cvj)=LENGTH us then
     if cnP<=LENGTH(getAppArgs tm) then source_checkedFabrication mode r env d tm major
       (mkAppN(EConst(rr_ctor rl)us)(rule_take cnP(getAppArgs tm))) else INR major
    else INR major | _ -> INR major)
  | SourceMajorEta -> (match getAppFn tm with EConst tn' us ->
    if tn'=tn /\ LENGTH(getAppArgs tm)=caps_etaParams caps /\ LENGTH us=LENGTH(cv_lparams cvT) /\
     source_capsNeverZero(cv_lparams cvT)us caps /\ ~(MEM tn source_reservedBasisNames) /\
     ~(MEM(caps_etaCtor caps)source_reservedBasisNames) /\ source_towerSlotsAll env tn(caps_etaFields caps) then
      let fab=mkAppN(EConst(caps_etaCtor caps)us)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps)) in
      if source_scopeAllowed d fab major then INR fab else INR major
    else INR major | _ -> INR major)
  | SourceMajorAnd -> (match getAppFn tm with EConst tn' us ->
    if tn'=tn /\ LENGTH(getAppArgs tm)=cnP /\ LENGTH(cv_lparams cvj)=LENGTH us /\
     source_andRescueSlots env(rr_ctor rl)cnP us then
      source_checkedFabrication mode r env d tm major
       (mkAppN(EConst(rr_ctor rl)us)(APPEND(getAppArgs tm)[EProj tn 0 major;EProj tn 1 major]))
    else INR major | _ -> INR major)`;;
let SOURCE_MAJOR_TYPED = new_definition
 `source_majorTyped mode r env d branch rl cvj cnP tn cvT caps major =
   source_bind(source_call_inferio r env d major)(\tm.
    source_bind(source_call_whnf r env d tm)(\w. source_majorAfter mode r env d branch rl cvj cnP tn cvT caps major w))`;;
let SOURCE_MAJOR_CONVERSION = new_definition
 `source_majorConversion mode r env d (recName:kname) rules major = if source_isCtorApp env major then INR major else
   match rules with [rl] -> (match Env_find env(rr_ctor rl) with SOME(CICtor cvj cnP cnF) ->
    (match getAppFn(source_piResult(cv_type cvj)) with EConst tn tus -> (match Env_find env tn with
     SOME(CIIndAll cvT caps) ->
      if rr_k rl then source_majorTyped mode r env d SourceMajorK rl cvj cnP tn cvT caps major else
      if rr_eta rl then source_majorTyped mode r env d SourceMajorEta rl cvj cnP tn cvT caps major else
      if tn=source_andName then source_majorTyped mode r env d SourceMajorAnd rl cvj cnP tn cvT caps major else INR major
     | _ -> INR major) | _ -> INR major) | _ -> INR major) | _ -> INR major`;;
let SOURCE_MAJOR_CONVERSION_REFERENCE = prove
 (`!mode r env d recName rules major.
   source_majorConversion mode r env d recName rules major=source_majorToCtor mode r env d recName rules major`,
  REWRITE_TAC[SOURCE_MAJOR_CONVERSION;SOURCE_MAJOR_TYPED;SOURCE_MAJOR_AFTER;SOURCE_MAJOR_TO_CTOR]);;
let source_major_branches_theorems=["SOURCE_MAJOR_CONVERSION_REFERENCE",SOURCE_MAJOR_CONVERSION_REFERENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MAJOR BRANCHES VERIFIED] %s\n%!" name)source_major_branches_theorems;;
