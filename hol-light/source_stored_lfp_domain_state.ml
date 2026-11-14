(* The persistent reading state retains former presentations and constructed
   constructor-domain companions together. Result-index correspondence and
   full recursive carrier construction are separate obligations. *)
open Con_leche;;
open Source_stored_lfp_state;;
open Source_stored_lfp_ctor_domains;;
let SOURCE_LFP_CONSTRUCTOR_COVERAGE = new_definition
 `source_lfpConstructorCoverage S env blocks <=>
   !D. MEM D blocks ==> source_lfpConstructorDomains S D env`;;
let SOURCE_LFP_READING_STATE = new_definition
 `source_lfpReadingState S env cval blocks <=>
   source_lfpFormerState S env cval blocks /\ source_lfpConstructorCoverage S env blocks`;;
let SOURCE_LFP_CONSTRUCTOR_COVERAGE_EXTEND = prove
 (`!S env next blocks. source_lfpConstructorCoverage S env blocks /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpConstructorCoverage S next blocks`,
  REWRITE_TAC[SOURCE_LFP_CONSTRUCTOR_COVERAGE] THEN MESON_TAC[SOURCE_LFP_CONSTRUCTOR_DOMAINS_EXTEND]);;
let SOURCE_LFP_CONSTRUCTOR_COVERAGE_APPEND = prove
 (`!S env blocks D. source_lfpConstructorCoverage S env blocks /\ source_lfpConstructorDomains S D env ==>
   source_lfpConstructorCoverage S env(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_CONSTRUCTOR_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let SOURCE_LFP_READING_STATE_EMPTY = prove
 (`!S cval. source_lfpReadingState S Env_empty cval []`,
  REWRITE_TAC[SOURCE_LFP_READING_STATE;SOURCE_LFP_FORMER_STATE_EMPTY;SOURCE_LFP_CONSTRUCTOR_COVERAGE;MEM]);;
let SOURCE_LFP_READING_STATE_APPEND = prove
 (`!S env cval next nextval blocks D.
   source_lfpReadingState S env cval blocks /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) /\
   source_lfpFormerState S next nextval(APPEND blocks[D]) /\ source_lfpConstructorDomains S D next ==>
   source_lfpReadingState S next nextval(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_READING_STATE] THEN
  MESON_TAC[SOURCE_LFP_CONSTRUCTOR_COVERAGE_EXTEND;SOURCE_LFP_CONSTRUCTOR_COVERAGE_APPEND]);;
let SOURCE_LFP_READING_STATE_CONSTRUCTOR = prove
 (`!S env cval blocks D m j fs n cv np nf.
   source_lfpReadingState S env cval blocks /\ MEM D blocks /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME n /\ Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\ source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_READING_STATE;SOURCE_LFP_CONSTRUCTOR_COVERAGE] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_CONSTRUCTOR_DOMAINS_LOOKUP THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_stored_lfp_domain_state_theorems=[
 "SOURCE_LFP_CONSTRUCTOR_COVERAGE_EXTEND",SOURCE_LFP_CONSTRUCTOR_COVERAGE_EXTEND;
 "SOURCE_LFP_CONSTRUCTOR_COVERAGE_APPEND",SOURCE_LFP_CONSTRUCTOR_COVERAGE_APPEND;
 "SOURCE_LFP_READING_STATE_EMPTY",SOURCE_LFP_READING_STATE_EMPTY;
 "SOURCE_LFP_READING_STATE_APPEND",SOURCE_LFP_READING_STATE_APPEND;
 "SOURCE_LFP_READING_STATE_CONSTRUCTOR",SOURCE_LFP_READING_STATE_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP DOMAIN STATE VERIFIED] %s\n%!" name)source_stored_lfp_domain_state_theorems;;
