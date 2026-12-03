(* Historical forty export bindings; Python compares exact encoded conclusions to the pinned ledger. *)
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
(* Fresh Linux audit: the exact historical forty export bindings above are
   preserved. Replace only the old live-session state check with full measured
   before/after state preservation and explicit empty hypotheses/free variables. *)
let encode_term th = Native_foundation_export_audit.native_export_hex
  (Native_foundation_export_audit.native_export_term (concl th))
let emit kind i th =
  Printf.printf "CLOUD_CHECKER5_TERM\t%s\t%d\t%d\t%d\t%s\n%!" kind i
    (List.length (hyp th)) (List.length (frees (concl th))) (encode_term th)
let () =
  let ax = axioms () and defs = definitions () and rw = basic_rewrites () in
  if not (Foundation_ledger.same_terms ax Checker5_prestate.before_axioms) ||
     not (Foundation_ledger.same_terms rw Checker5_prestate.before_rewrites) ||
     List.length defs < List.length Checker5_prestate.before_definitions ||
     not (Foundation_ledger.same_terms
       (Foundation_ledger.drop (List.length defs - List.length Checker5_prestate.before_definitions) defs)
       Checker5_prestate.before_definitions)
  then failwith "CLOUD CHECKER5 changed prior axiom/definition/rewrite registry";
  if not (List.for_all (fun th -> hyp th = []) (ax @ defs @ rw))
  then failwith "CLOUD CHECKER5 open state theorem";
  if not (List.for_all (fun row -> List.mem row (types ())) Checker5_prestate.before_types) ||
     not (List.for_all (fun row -> List.mem row (constants ())) Checker5_prestate.before_constants)
  then failwith "CLOUD CHECKER5 changed prior types/constants";
  if List.length exports <> 40 then failwith "CLOUD CHECKER5 wrong export count";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("CLOUD CHECKER5 open export " ^ name);
    Printf.printf "[CLOUD CHECKER5 EXPORT] %s %s\n%!" name (encode_term th);
    Printf.printf "CLOUD_CHECKER5_CLOSED\t%s\t0\t0\n%!" name) exports;
  List.iteri (emit "AXIOM") ax;
  List.iteri (emit "DEFINITION") defs;
  List.iteri (emit "REWRITE") rw;
  List.iteri (fun i (n,a) -> Printf.printf "CLOUD_CHECKER5_TYPE\t%d\t%s\t%d\n%!" i
    (Native_foundation_export_audit.native_export_hex n) a) (types ());
  List.iteri (fun i (n,t) -> Printf.printf "CLOUD_CHECKER5_CONSTANT\t%d\t%s\t%s\n%!" i
    (Native_foundation_export_audit.native_export_hex n)
    (Native_foundation_export_audit.native_export_hex (Native_foundation_export_audit.native_export_type t))) (constants ());
  Printf.printf "CLOUD_CHECKER5_PASS exports=40 axioms=%d definitions=%d rewrites=%d new_definitions=%d\n%!"
    (List.length ax) (List.length defs) (List.length rw)
    (List.length defs - List.length Checker5_prestate.before_definitions)
