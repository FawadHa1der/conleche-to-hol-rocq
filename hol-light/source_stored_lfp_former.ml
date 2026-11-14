(* Named values retain the actual frozen raw parameter/index telescopes.
   Equality is an installation property, separate from the carrier core. *)
open Con_leche;;
open Source_stored_lfp_data;;
open Source_hole_values;;
let SOURCE_LFP_NAMED_FORMER = new_definition
 `source_lfpNamedFormer S D m phi=
   source_holeFamily S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(\i. st_empty S)
    (source_lfpOwnParams D m)(\values.
     source_holeFamily S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
      (source_consValues values(\i. st_empty S))(source_lfpIndices D m)(\indices.
       st_app S(source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))m)
        (source_tupW S(source_lfpIndexLevel D phi m)indices)))`;;
let SOURCE_LFP_FORMER_VALUES = new_definition
 `source_lfpFormerValues S D env cval <=> !m n.
   source_nthOption(source_lfpNames D)m=SOME n ==> ?cv caps.
   Env_find env n=SOME(CIIndAll cv caps) /\ cv_name cv=n /\
   (!phi. cval n phi=source_lfpNamedFormer S D m phi)`;;
let SOURCE_LFP_NAMED_FORMER_PARAMS = prove
 (`!S D m phi values. SetTheory S /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(\i. st_empty S)
     (source_lfpOwnParams D m)values ==>
   spine_apps S(source_lfpNamedFormer S D m phi)values=
    source_holeFamily S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
     (source_consValues values(\i. st_empty S))(source_lfpIndices D m)(\indices.
      st_app S(source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))m)
       (source_tupW S(source_lfpIndexLevel D phi m)indices))`,
  REWRITE_TAC[SOURCE_LFP_NAMED_FORMER] THEN SIMP_TAC[SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_LFP_NAMED_FORMER_APPLIED = prove
 (`!S D m phi values indices. SetTheory S /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(\i. st_empty S)
    (source_lfpOwnParams D m)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (source_consValues values(\i. st_empty S))(source_lfpIndices D m)indices ==>
   spine_apps S(spine_apps S(source_lfpNamedFormer S D m phi)values)indices=
    st_app S(source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))m)
     (source_tupW S(source_lfpIndexLevel D phi m)indices)`,
  SIMP_TAC[SOURCE_LFP_NAMED_FORMER_PARAMS;SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_LFP_FORMER_VALUES_EXTEND = prove
 (`!S D env cval next nextval. source_lfpFormerValues S D env cval /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci /\
     (!phi. nextval n phi=cval n phi)) ==>
   source_lfpFormerValues S D next nextval`,
  REWRITE_TAC[SOURCE_LFP_FORMER_VALUES] THEN MESON_TAC[]);;
let source_stored_lfp_former_theorems=[
 "SOURCE_LFP_NAMED_FORMER_PARAMS",SOURCE_LFP_NAMED_FORMER_PARAMS;
 "SOURCE_LFP_NAMED_FORMER_APPLIED",SOURCE_LFP_NAMED_FORMER_APPLIED;
 "SOURCE_LFP_FORMER_VALUES_EXTEND",SOURCE_LFP_FORMER_VALUES_EXTEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP FORMER VERIFIED] %s\n%!" name)source_stored_lfp_former_theorems;;
