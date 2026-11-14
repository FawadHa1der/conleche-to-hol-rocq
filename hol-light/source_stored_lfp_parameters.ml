(* Common and member parameter fits are retained at their original raw
   telescopes.  The property is frozen, so later environment growth does
   not change it or add a new parameter-satisfaction premise. *)
open Con_leche;;
open Source_stored_lfp_data;;
let SOURCE_LFP_PARAMETER_COHERENCE = new_definition
 `source_lfpParameterCoherence S D <=> !m n phi base values.
   source_nthOption(source_lfpNames D)m=SOME n ==>
   (source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpOwnParams D m)values <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpParams D)values)`;;
let SOURCE_LFP_MEMBER_PARAMETER_SAT = prove
 (`!S D m n phi base values. source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpOwnParams D m)values ==>
   source_lfpParamSat S D phi(source_consValues values base)`,
  REWRITE_TAC[SOURCE_LFP_PARAMETER_COHERENCE;SOURCE_LFP_PARAM_SAT] THEN MESON_TAC[]);;
let SOURCE_LFP_PARAMETER_SAT_MEMBER = prove
 (`!S D m n phi params. source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\ source_lfpParamSat S D phi params ==>
   ?base values. params=source_consValues values base /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpOwnParams D m)values`,
  REWRITE_TAC[SOURCE_LFP_PARAMETER_COHERENCE;SOURCE_LFP_PARAM_SAT] THEN MESON_TAC[]);;
let source_stored_lfp_parameters_theorems=[
 "SOURCE_LFP_MEMBER_PARAMETER_SAT",SOURCE_LFP_MEMBER_PARAMETER_SAT;
 "SOURCE_LFP_PARAMETER_SAT_MEMBER",SOURCE_LFP_PARAMETER_SAT_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP PARAMETERS VERIFIED] %s\n%!" name)source_stored_lfp_parameters_theorems;;
