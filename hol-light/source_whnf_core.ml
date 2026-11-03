(* Exact pinned weak-head core. Projection misses return the original node;
   constants are values here, and delta unfolding belongs to the outer loop. *)
open Con_leche;;
open Source_syntax;;
open Source_list_inst;;
open Source_inference;;
open Source_literal_ops;;
open Source_lambda;;
open Source_iota;;
open Source_major;;
let SOURCE_PROJ_CERT = new_definition
 `source_projCert env c (args:kexpr list) <=> match Env_find env c with
    SOME (CICtor cv np nf) -> ~(source_peelPis (LENGTH args) (cv_type cv) = NONE) | _ -> F`;;
let SOURCE_PROJ_CERT_AT = new_definition
 `source_projCertAt env verified c args <=> if verified then source_projCert env c args else T`;;
let SOURCE_REDUCE_PROJ_CORE = new_definition
 `source_reduceProjCore mode r env depth sn i c = source_bind (source_projLitToCtor r env depth c) (\c'.
    match Env_findProj env sn i with SOME entry ->
      (match getAppFn c' with EConst k us ->
        let args = getAppArgs c' in
        if k = source_pe_ctor entry /\ i < source_pe_numfields entry /\
          LENGTH args = source_pe_numparams entry + source_pe_numfields entry /\
          LENGTH us = LENGTH (source_pe_levelparams entry) /\ source_entryFireOk entry us then
          if source_projCertAt env (source_verifiedChecks mode) k args then
            INR (SOME (source_nth (source_pe_numparams entry + i) args)) else INR NONE
        else INR NONE | _ -> INR NONE)
    | NONE -> INR NONE)`;;
let SOURCE_WHNF_CORE_APP = new_definition
 `source_whnfCoreApp mode r env cheap depth f' a = match f' with
    ELam ty body -> source_call_whnfcore r cheap env depth (source_inst1 a 0 body)
    | _ -> source_bind (source_runIota mode r env depth (EApp f' a)) (\step.
      match step with SOME e'' -> source_call_whnfcore r cheap env depth e'' | NONE -> INR (EApp f' a))`;;
let SOURCE_WHNF_CORE_BODY = new_recursive_definition expr_RECURSION
 `(!mode r env cheap depth i. source_whnfCoreBody mode r env cheap depth (EBVar i) = source_fail SourceUnsupported SourceCoreReductionUnsupported) /\
  (!mode r env cheap depth i ty. source_whnfCoreBody mode r env cheap depth (EFVar i ty) = INR (EFVar i ty)) /\
  (!mode r env cheap depth u. source_whnfCoreBody mode r env cheap depth (ESort u) = INR (ESort u)) /\
  (!mode r env cheap depth c us. source_whnfCoreBody mode r env cheap depth (EConst c us) = INR (EConst c us)) /\
  (!mode r env cheap depth f a. source_whnfCoreBody mode r env cheap depth (EApp f a) =
    source_bind (source_call_whnfcore r cheap env depth f) (\f'. source_whnfCoreApp mode r env cheap depth f' a)) /\
  (!mode r env cheap depth ty b. source_whnfCoreBody mode r env cheap depth (ELam ty b) = INR (ELam ty b)) /\
  (!mode r env cheap depth ty b. source_whnfCoreBody mode r env cheap depth (EForall ty b) = INR (EForall ty b)) /\
  (!mode r env cheap depth ty v b. source_whnfCoreBody mode r env cheap depth (ELet ty v b) =
    source_call_whnfcore r cheap env depth (source_inst1 v 0 b)) /\
  (!mode r env cheap depth l. source_whnfCoreBody mode r env cheap depth (ELit l) = INR (ELit l)) /\
  (!mode r env cheap depth sn i pe. source_whnfCoreBody mode r env cheap depth (EProj sn i pe) =
    source_bind (if cheap then source_call_whnfcore r T env depth pe else source_call_whnf r env depth pe) (\c.
      source_bind (source_reduceProjCore mode r env depth sn i c) (\step.
        match step with SOME e' -> source_call_whnfcore r cheap env depth e' | NONE -> INR (EProj sn i pe))))`;;
let SOURCE_CORE_BETA_BODY = prove
 (`!mode r env cheap depth f a ty b. source_call_whnfcore r cheap env depth f = INR (ELam ty b) ==>
    source_whnfCoreBody mode r env cheap depth (EApp f a) = source_call_whnfcore r cheap env depth (source_inst1 a 0 b)`,
  SIMP_TAC[SOURCE_WHNF_CORE_BODY; SOURCE_BIND_INR; SOURCE_WHNF_CORE_APP]);;
let SOURCE_CORE_PROJECTION_MISS = prove
 (`!mode r env cheap depth sn i pe c.
    (if cheap then source_call_whnfcore r T env depth pe else source_call_whnf r env depth pe) = INR c /\
    source_reduceProjCore mode r env depth sn i c = INR NONE ==>
    source_whnfCoreBody mode r env cheap depth (EProj sn i pe) = INR (EProj sn i pe)`,
  SIMP_TAC[SOURCE_WHNF_CORE_BODY; SOURCE_BIND_INR]);;
let SOURCE_CORE_PROJECTION_FIRE = prove
 (`!mode r env cheap depth sn i pe c out.
    (if cheap then source_call_whnfcore r T env depth pe else source_call_whnf r env depth pe) = INR c /\
    source_reduceProjCore mode r env depth sn i c = INR (SOME out) ==>
    source_whnfCoreBody mode r env cheap depth (EProj sn i pe) = source_call_whnfcore r cheap env depth out`,
  SIMP_TAC[SOURCE_WHNF_CORE_BODY; SOURCE_BIND_INR]);;
let SOURCE_CORE_CONSTANT_NO_DELTA = prove
 (`!mode r env cheap depth c us. source_whnfCoreBody mode r env cheap depth (EConst c us) = INR (EConst c us)`,
  REWRITE_TAC[SOURCE_WHNF_CORE_BODY]);;
let SOURCE_PROJECTION_MISS_DECLINES = prove
 (`!env sn i pe te c us. getAppFn te = EConst c us /\ Env_findProj env c i = NONE ==>
    source_inferProjection env sn i pe te = source_fail SourceUnsupported SourceMissingContainer`,
  SIMP_TAC[SOURCE_INFER_PROJECTION]);;
let SOURCE_PROJECTION_WRONG_NAME_DECLINES = prove
 (`!env sn i pe te c us entry. getAppFn te = EConst c us /\ Env_findProj env c i = SOME entry /\ ~(c = sn) ==>
    source_inferProjection env sn i pe te = source_fail SourceUnsupported SourceMissingContainer`,
  SIMP_TAC[SOURCE_INFER_PROJECTION]);;
let source_whnf_core_theorems = [
 "SOURCE_CORE_BETA_BODY",SOURCE_CORE_BETA_BODY;
 "SOURCE_CORE_PROJECTION_MISS",SOURCE_CORE_PROJECTION_MISS;
 "SOURCE_CORE_PROJECTION_FIRE",SOURCE_CORE_PROJECTION_FIRE;
 "SOURCE_CORE_CONSTANT_NO_DELTA",SOURCE_CORE_CONSTANT_NO_DELTA;
 "SOURCE_PROJECTION_MISS_DECLINES",SOURCE_PROJECTION_MISS_DECLINES;
 "SOURCE_PROJECTION_WRONG_NAME_DECLINES",SOURCE_PROJECTION_WRONG_NAME_DECLINES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE WHNF CORE VERIFIED] %s\n%!" name) source_whnf_core_theorems;;
