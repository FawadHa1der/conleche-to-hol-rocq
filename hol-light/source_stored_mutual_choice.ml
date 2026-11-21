(* Selection of a stored block is independent of which member of its
   actual mutual group triggered the query. The environment fixes the
   complete member table in each retained former entry. *)
open Con_leche;;
open Source_stored_datum_choice;;
open Source_stored_lfp_state;;
open Source_stored_group_selection;;
let SOURCE_LFP_RECORD_NAMES_AGREE = prove
 (`!S D E env cval n.
   source_lfpFormerRecord S D env cval /\ source_lfpFormerRecord S E env cval /\
   MEM n(source_lfpNames D) /\ MEM n(source_lfpNames E) ==>
   source_lfpNames D=source_lfpNames E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m cv caps. source_lfpFormerEntry D env m n cv caps`
   (X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `?j cv' caps'. source_lfpFormerEntry E env j n cv' caps'`
   (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `cv':constant_val`(X_CHOOSE_THEN `caps':ind_caps` ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  MP_TAC(ASSUME `source_lfpFormerEntry D env m n cv caps`) THEN
  MP_TAC(ASSUME `source_lfpFormerEntry E env j n cv' caps'`) THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN MESON_TAC[injectivity "option";injectivity "constant_info"]);;
let SOURCE_STORED_DATUM_MUTUAL = prove
 (`!S env cval blocks D n m.
   source_lfpFormerRecords S env cval blocks /\ MEM D blocks /\
   MEM n(source_lfpNames D) /\ MEM m(source_lfpNames D) ==>
   source_storedDatum blocks n=source_storedDatum blocks m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_STORED_DATUM] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `E:source_lfp_datum` THEN
  ASM_CASES_TAC `MEM(E:source_lfp_datum)blocks` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S D env cval /\ source_lfpFormerRecord S E env cval` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_LFP_RECORD_NAMES_AGREE]);;
let source_stored_mutual_choice_theorems=[
 "SOURCE_LFP_RECORD_NAMES_AGREE",SOURCE_LFP_RECORD_NAMES_AGREE;
 "SOURCE_STORED_DATUM_MUTUAL",SOURCE_STORED_DATUM_MUTUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED MUTUAL CHOICE VERIFIED] %s\n%!" name)source_stored_mutual_choice_theorems;;
