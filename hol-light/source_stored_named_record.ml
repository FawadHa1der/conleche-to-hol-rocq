(* Choice needs coverage only for the name actually selected by execution.
   Native noncontainers need no artificial datum in the surrounding store. *)
open Con_leche;;
open Source_stored_datum_choice;;
open Source_stored_group_selection;;
open Source_stored_prior_records;;
open Source_stored_lfp_names;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_domain_state;;
open Source_block_telescope;;
let SOURCE_STORED_NAMED_DATUM_SELECTED = prove
 (`!blocks n. (?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n) ==>
   MEM(source_storedDatum blocks n)blocks /\ MEM n(source_lfpNames(source_storedDatum blocks n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_STORED_DATUM] THEN
  CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let SOURCE_STORED_NAMED_DATUM_FORMER = prove
 (`!S env cval blocks n cv caps.
   source_lfpFormerRecords S env cval blocks /\ Env_find env n=SOME(CIIndAll cv caps) /\
   (?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n) ==>
   let D=source_storedDatum blocks n in let m=source_lfpMember D n in
   MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
   m<source_lfpWidth D /\ source_lfpFormerRecord S D env cval /\
   source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`blocks:source_lfp_datum list`;`n:kname`]SOURCE_STORED_NAMED_DATUM_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_storedDatum blocks n`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerRecord S(source_storedDatum blocks n)env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX_LOOKUP;SOURCE_LFP_LEVEL_PARAMS_LOOKUP]);;
let SOURCE_STORED_NAMED_DATUM_SUPPORTED = prove
 (`!S env cval blocks n cv caps.
   source_lfpStoredRecords S env cval blocks /\ Env_find env n=SOME(CIIndAll cv caps) /\
   (?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n) ==>
   let D=source_storedDatum blocks n in let m=source_lfpMember D n in
   MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
   m<source_lfpWidth D /\ source_lfpFormerRecord S D env cval /\
   source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D /\
   source_lfpConstructorDomains S D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_LFP_STORED_RECORDS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_NAMED_DATUM_FORMER) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_NAME_COVERAGE]);;
let source_stored_named_record_theorems=[
 "SOURCE_STORED_NAMED_DATUM_SELECTED",SOURCE_STORED_NAMED_DATUM_SELECTED;
 "SOURCE_STORED_NAMED_DATUM_FORMER",SOURCE_STORED_NAMED_DATUM_FORMER;
 "SOURCE_STORED_NAMED_DATUM_SUPPORTED",SOURCE_STORED_NAMED_DATUM_SUPPORTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED NAMED RECORD VERIFIED] %s\n%!" name)source_stored_named_record_theorems;;
