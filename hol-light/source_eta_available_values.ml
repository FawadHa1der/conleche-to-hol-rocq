(* During former construction a fresh eta constructor may not yet exist.
   Construction is required exactly for families with a visible constructor,
   which is the lookup guard of the actual major conversion path. *)
open Con_leche;;
open Source_eta_build_family;;
let SOURCE_ETA_AVAILABLE_VALUES = new_definition
 `source_etaAvailableValues S cval env <=> !tn former caps ctor np nf.
   Env_find env tn=SOME(CIIndAll former caps) /\
   Env_find env(caps_etaCtor caps)=SOME(CICtor ctor np nf) ==>
   source_etaBuildFamily S cval env tn former caps`;;
let SOURCE_ETA_BUILD_AVAILABLE = prove
 (`!S cval env. source_etaBuildValues S cval env ==> source_etaAvailableValues S cval env`,
  REWRITE_TAC[SOURCE_ETA_BUILD_VALUES;SOURCE_ETA_AVAILABLE_VALUES] THEN MESON_TAC[]);;
let source_eta_available_values_theorems=["SOURCE_ETA_BUILD_AVAILABLE",SOURCE_ETA_BUILD_AVAILABLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ETA AVAILABLE VALUES VERIFIED] %s\n%!" name)source_eta_available_values_theorems;;
