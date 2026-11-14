(* The former portion of a stored presentation is persistent.  Canonical
   constructor readings are a separate forthcoming component; this state
   deliberately does not claim that those readings have been constructed. *)
open Con_leche;;
open Source_stored_lfp_access;;
open Source_stored_lfp_former;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_parameters;;
open Source_basis_grading;;
let SOURCE_LFP_FORMER_RECORD = new_definition
 `source_lfpFormerRecord S D env cval <=>
   source_lfpCore S D /\ source_lfpFormerSyntax D env /\ source_lfpFormerValues S D env cval /\
   source_lfpParameterCoherence S D /\ source_lfpLevelParams D env /\
   source_lfpWidth D=source_lfpMembers D /\
   GradedTransfer S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`;;
let SOURCE_LFP_FORMER_RECORDS = new_definition
 `source_lfpFormerRecords S env cval blocks <=> !D. MEM D blocks ==> source_lfpFormerRecord S D env cval`;;
let SOURCE_LFP_FORMER_COVER = new_definition
 `source_lfpFormerCover env blocks <=> !n cv caps. Env_find env n=SOME(CIIndAll cv caps) ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n`;;
let SOURCE_LFP_FORMER_STATE = new_definition
 `source_lfpFormerState S env cval blocks <=>
   source_lfpFormerRecords S env cval blocks /\ source_lfpFormerCover env blocks`;;
let SOURCE_LFP_FORMER_RECORD_EXTEND = prove
 (`!S D env cval next nextval. source_lfpFormerRecord S D env cval /\
   GradedTransfer S cval env nextval next /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci /\ (!phi. nextval n phi=cval n phi)) ==>
   source_lfpFormerRecord S D next nextval`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_SYNTAX_EXTEND];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_VALUES_EXTEND];
    ASM_MESON_TAC[SOURCE_LFP_LEVEL_PARAMS_EXTEND];
    ASM_MESON_TAC[SOURCE_GRADED_TRANSFER_TRANS]]);;
let SOURCE_LFP_FORMER_RECORDS_EXTEND = prove
 (`!S env cval next nextval blocks. source_lfpFormerRecords S env cval blocks /\
   GradedTransfer S cval env nextval next /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci /\ (!phi. nextval n phi=cval n phi)) ==>
   source_lfpFormerRecords S next nextval blocks`,
  REWRITE_TAC[SOURCE_LFP_FORMER_RECORDS] THEN MESON_TAC[SOURCE_LFP_FORMER_RECORD_EXTEND]);;
let SOURCE_LFP_FORMER_RECORDS_APPEND = prove
 (`!S env cval blocks D. source_lfpFormerRecords S env cval blocks /\ source_lfpFormerRecord S D env cval ==>
   source_lfpFormerRecords S env cval(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_FORMER_RECORDS;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let SOURCE_LFP_FORMER_STATE_EMPTY = prove
 (`!S cval. source_lfpFormerState S Env_empty cval []`,
  REWRITE_TAC[SOURCE_LFP_FORMER_STATE;SOURCE_LFP_FORMER_RECORDS;SOURCE_LFP_FORMER_COVER;MEM;
   ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_LFP_FORMER_STATE_FIND = prove
 (`!S env cval blocks n cv caps. source_lfpFormerState S env cval blocks /\
   Env_find env n=SOME(CIIndAll cv caps) ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
    source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m n cv caps /\
    cv_lparams cv=source_lfpLparams D`,
  REWRITE_TAC[SOURCE_LFP_FORMER_STATE;SOURCE_LFP_FORMER_RECORDS;SOURCE_LFP_FORMER_COVER] THEN
  MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX_LOOKUP;SOURCE_LFP_LEVEL_PARAMS_LOOKUP]);;
let source_stored_lfp_state_theorems=[
 "SOURCE_LFP_FORMER_RECORD_EXTEND",SOURCE_LFP_FORMER_RECORD_EXTEND;
 "SOURCE_LFP_FORMER_RECORDS_EXTEND",SOURCE_LFP_FORMER_RECORDS_EXTEND;
 "SOURCE_LFP_FORMER_RECORDS_APPEND",SOURCE_LFP_FORMER_RECORDS_APPEND;
 "SOURCE_LFP_FORMER_STATE_EMPTY",SOURCE_LFP_FORMER_STATE_EMPTY;
 "SOURCE_LFP_FORMER_STATE_FIND",SOURCE_LFP_FORMER_STATE_FIND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP STATE VERIFIED] %s\n%!" name)source_stored_lfp_state_theorems;;
