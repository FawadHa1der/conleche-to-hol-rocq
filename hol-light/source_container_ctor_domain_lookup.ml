(* Selected constructor lookup uses record coverage only. *)
open Con_leche;;
open Source_container_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_ctor_domains;;
let SOURCE_LFP_CONTAINER_READING_STATE_CONSTRUCTOR = prove
 (`!S env cval blocks D m j fs n cv np nf.
   source_lfpContainerReadingState S env cval blocks /\ MEM D blocks /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME n /\ Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\ source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONSTRUCTOR_COVERAGE] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_CONSTRUCTOR_DOMAINS_LOOKUP THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_container_ctor_domain_lookup_theorems=[
 "SOURCE_LFP_CONTAINER_READING_STATE_CONSTRUCTOR",SOURCE_LFP_CONTAINER_READING_STATE_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER DECODED VERIFIED] %s\n%!" name)source_container_ctor_domain_lookup_theorems;;
