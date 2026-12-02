(* The session entry initializer remains inside its queue loop. These exact
   pure helpers are copied from the accepted source rather than imported from
   its uninitialized global; no axiom or theorem oracle is added. *)
open Hol_fast

let native_session_check_closed_state () =
  let actual = axioms () in
  if List.length actual <> 3 ||
     not (List.for_all (fun th -> hyp th = []) actual) ||
     not (List.for_all
       (fun expected -> List.exists (fun th -> aconv expected (concl th)) actual)
       Native_core_audit.native_core_expected_axioms)
  then failwith "NATIVE SESSION: unexpected axiom set";
  if not (List.for_all (fun th -> hyp th = []) (definitions ())) ||
     not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))
  then failwith "NATIVE SESSION: open definition or basic rewrite"

(* Newly recorded structural conclusion ledger; not a comparison to old encoded conclusions. *)
open Hol_fast;;
let exports = [
  "Complete_nat.N_REC_INTERP", Con_leche.Complete_nat.N_REC_INTERP;
  "Complete_nat.N_INSTALL_MODEL", Con_leche.Complete_nat.N_INSTALL_MODEL;
  "Complete_nat.N_INSTALL_PRED", Con_leche.Complete_nat.N_INSTALL_PRED;
  "Complete_nat.N_INSTALLED_LOOKUPS", Con_leche.Complete_nat.N_INSTALLED_LOOKUPS;
  "Complete_nat.N_INSTALLED_VALUES", Con_leche.Complete_nat.N_INSTALLED_VALUES;
  "Complete_zero.Z_REC_PROPS", Con_leche.Complete_zero.Z_REC_PROPS;
  "Complete_zero.Z_FALSE_INSTALL", Con_leche.Complete_zero.Z_FALSE_INSTALL;
  "Complete_zero.Z_EMPTY_INSTALL", Con_leche.Complete_zero.Z_EMPTY_INSTALL;
  "Complete_eq.E_REFL_INTERP", Con_leche.Complete_eq.E_REFL_INTERP;
  "Complete_eq.E_REC_INTERP", Con_leche.Complete_eq.E_REC_INTERP;
  "Complete_eq.E_INSTALL_PRED", Con_leche.Complete_eq.E_INSTALL_PRED;
  "Complete_eq.E_INSTALL_MODEL", Con_leche.Complete_eq.E_INSTALL_MODEL;
  "Complete_quot.Q_TYPE_INTERP", Con_leche.Complete_quot.Q_TYPE_INTERP;
  "Complete_quot.Q_MK_INTERP", Con_leche.Complete_quot.Q_MK_INTERP;
  "Complete_quot.Q_LIFT_INTERP", Con_leche.Complete_quot.Q_LIFT_INTERP;
  "Complete_quot.Q_IND_INTERP", Con_leche.Complete_quot.Q_IND_INTERP;
  "Complete_quot.Q_SOUND_INTERP", Con_leche.Complete_quot.Q_SOUND_INTERP;
  "Complete_quot.Q_INSTALL_PRED", Con_leche.Complete_quot.Q_INSTALL_PRED;
  "Complete_quot.Q_INSTALL_MODEL", Con_leche.Complete_quot.Q_INSTALL_MODEL;
  "LFPFAMSET_EQ", Con_leche.LFPFAMSET_EQ;
  "LFPFAMSET_INDUCTION", Con_leche.LFPFAMSET_INDUCTION;
  "DENOTES_FUNCTIONAL", Con_leche.DENOTES_FUNCTIONAL;
  "RED_SOUND", Con_leche.RED_SOUND;
  "DEFEQ_SOUND", Con_leche.DEFEQ_SOUND;
  "DEFEQIN_SOUND", Con_leche.DEFEQIN_SOUND;
  "INFER_SOUND", Con_leche.INFER_SOUND;
  "WHNF_SOUND", Con_leche.WHNF_SOUND;
  "INFERTYPE_SOUND", Con_leche.INFERTYPE_SOUND;
  "ISDEFEQ_SOUND", Con_leche.ISDEFEQ_SOUND;
  "CHECKDECLSPURE_SOUND", Con_leche.CHECKDECLSPURE_SOUND;
  "CHECKDECLS_SOUND", Con_leche.CHECKDECLS_SOUND;
  "PARSECHUNKS_JSONWITHTHEOREMFALSE", Con_leche.PARSECHUNKS_JSONWITHTHEOREMFALSE;
  "MODEL_EXISTS", Con_leche.MODEL_EXISTS;
  "NO_PROOF_OF_FALSE_CACHED", Con_leche.NO_PROOF_OF_FALSE_CACHED;
  "NO_PROOF_OF_EMPTY_CACHED", Con_leche.NO_PROOF_OF_EMPTY_CACHED;
  "NO_FALSE_THEOREM_ACCEPTED", Con_leche.NO_FALSE_THEOREM_ACCEPTED;
  "NO_FALSE_DECLARATION", Con_leche.NO_FALSE_DECLARATION;
  "MODEL_EXISTS_FROM_CORE", Con_leche.MODEL_EXISTS_FROM_CORE;
  "NO_PROOF_OF_FALSE_FROM_CORE", Con_leche.NO_PROOF_OF_FALSE_FROM_CORE;
  "NO_FALSE_DECLARATION_FROM_CORE", Con_leche.NO_FALSE_DECLARATION_FROM_CORE;
];;
let () =
  if List.length exports <> 40 then failwith "NATIVE CHECKER5 AUDIT: wrong export count";
  List.iter (fun (name,th) ->
    if hyp th <> [] then failwith ("NATIVE CHECKER5 AUDIT: open export " ^ name);
    Printf.printf "[NATIVE CHECKER5 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE CHECKER5 EXPORT AUDIT PASS] closed_exports=40 exactly_three_source_axioms=true\n%!";;
