(* Pinned equality certificates, with inference and comparison in their actual
   source order. Their semantic proofs are composed at the hereditary knot. *)
open Con_leche;;
open Source_inference;;
open Source_quick;;
open Source_proof_irrel;;
open Source_major;;
open Source_prop_read;;
let SOURCE_PROP_IRREL = new_definition
 `source_propIrrel r env d a b = if source_notProofFast env a \/ source_notProofFast env b then INR F else
    if source_isProofFast env a /\ source_isProofFast env b then INR T else source_proofIrrel r env d a b`;;
let SOURCE_ETA_CTOR_SHAPE = new_definition
 `source_etaCtorShape env a <=> match getAppFn a with EConst c us ->
    (match Env_find env c with SOME (CICtor cv np nf) -> LENGTH (getAppArgs a) = np+nf | _ -> F) | _ -> F`;;
let SOURCE_STRUCT_ETA_WITH = new_definition
 `source_structEtaCertWith r env d a b wtb = match getAppFn a with EConst c us ->
    (match Env_find env c with SOME (CICtor cvc cnP cnF) ->
      if LENGTH (getAppArgs a) = cnP+cnF then (match getAppFn wtb with EConst tn vs ->
        (match Env_find env tn with SOME (CIIndAll cvT caps) ->
          if caps_eta caps /\ caps_etaCtor caps=c /\ ~(MEM tn source_reservedBasisNames) /\ ~(MEM c source_reservedBasisNames) /\
            LENGTH (getAppArgs wtb) = caps_etaParams caps /\ LENGTH vs = LENGTH (cv_lparams cvT) /\
            cv_lparams cvc = cv_lparams cvT /\ source_towerSlotsAll env tn (caps_etaFields caps) then
            source_bind (source_liftFueled SourceUniverseMismatch (uc_equivList us vs)) (\ul. if ul then
              source_bind (source_defEqList r env d (rule_take (caps_etaParams caps) (getAppArgs a)) (getAppArgs wtb)) (\ps.
                if ps then source_defEqList r env d (rule_drop (caps_etaParams caps) (getAppArgs a))
                  (MAP (\j. EProj tn j b) (source_indices (caps_etaFields caps))) else INR F) else INR F)
          else INR F | _ -> INR F) | _ -> INR F) else INR F | _ -> INR F) | _ -> INR F`;;
let SOURCE_STRUCT_ETA_CERT = new_definition
 `source_structEtaCert r env d a b = if source_etaCtorShape env a then
    source_bind (source_call_inferio r env d b) (\tb. source_bind (source_call_whnf r env d tb)
      (\wtb. source_structEtaCertWith r env d a b wtb)) else INR F`;;
let SOURCE_STRUCT_UNIT_CERT = new_definition
 `source_structUnitCert r env d a b = source_bind (source_call_inferio r env d a) (\ta.
    source_bind (source_call_whnf r env d ta) (\wta. match getAppFn wta with EConst tn us ->
      (match Env_find env tn with SOME (CIIndAll cvT caps) ->
        if caps_unitlike caps /\ ~(MEM tn source_reservedBasisNames) /\
          LENGTH (getAppArgs wta) = caps_unitParams caps /\ LENGTH us = LENGTH (cv_lparams cvT) then
          source_bind (source_call_inferio r env d b) (\tb. source_bind (source_call_whnf r env d tb) (\wtb.
            match wtb with EForall A B -> INR F | _ -> source_call_defeq r env d wta wtb)) else INR F
        | _ -> INR F) | _ -> INR F))`;;
let SOURCE_STUCK_IRREL = new_definition
 `source_stuckIrrel r env d a b = source_bind (source_structEtaCert r env d a b) (\ea. if ea then INR T else
    source_bind (source_structEtaCert r env d b a) (\eb. if eb then INR T else
      source_bind (source_structUnitCert r env d a b) (\eu. if eu then INR T else source_proofIrrel r env d a b)))`;;
let SOURCE_STRUCT_ETA_SHAPE_FIRST = prove
 (`!r env d a b. ~source_etaCtorShape env a ==> source_structEtaCert r env d a b = INR F`,
  SIMP_TAC[SOURCE_STRUCT_ETA_CERT]);;
let SOURCE_PROP_FAST_REJECT = prove
 (`!r env d a b. source_notProofFast env a \/ source_notProofFast env b ==> source_propIrrel r env d a b = INR F`,
  SIMP_TAC[SOURCE_PROP_IRREL]);;
let SOURCE_PROP_FAST_ACCEPT = prove
 (`!r env d a b. source_isProofFast env a /\ source_isProofFast env b ==> source_propIrrel r env d a b = INR T`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `~source_notProofFast env a /\ ~source_notProofFast env b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FAST_ARMS_EXCLUSIVE]; ASM_REWRITE_TAC[SOURCE_PROP_IRREL]]);;
let SOURCE_STUCK_FIRST_ETA = prove
 (`!r env d a b. source_structEtaCert r env d a b = INR T ==> source_stuckIrrel r env d a b = INR T`,
  SIMP_TAC[SOURCE_STUCK_IRREL; SOURCE_BIND_INR]);;
let source_certificates_theorems = [
 "SOURCE_STRUCT_ETA_SHAPE_FIRST",SOURCE_STRUCT_ETA_SHAPE_FIRST;
 "SOURCE_PROP_FAST_REJECT",SOURCE_PROP_FAST_REJECT;
 "SOURCE_PROP_FAST_ACCEPT",SOURCE_PROP_FAST_ACCEPT;
 "SOURCE_STUCK_FIRST_ETA",SOURCE_STUCK_FIRST_ETA];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE CERTIFICATES VERIFIED] %s\n%!" name) source_certificates_theorems;;
