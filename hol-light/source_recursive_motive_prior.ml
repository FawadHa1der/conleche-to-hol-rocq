(* Numeric IH target bounds select actual earlier motive positions in
   the unchanged source slot reader. *)
open Con_leche;;
open Source_recursive_slot_order;;
open Source_slot_motive_prior;;
let SOURCE_MOTIVE_BEFORE_PREFIX = prove
 (`!slots c s. s<=LENGTH slots /\ c<LENGTH(FILTER source_isMotive(source_take s slots)) ==>
   ?i. source_motiveSlot(SourceClassRead slots [])c=SOME i /\ i<s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c<LENGTH(FILTER(\j. source_isMotive(source_getDefault slots j source_defaultSlot))(list_of_seq(\j:num. j)s))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_MOTIVE_PREFIX_COUNT];ALL_TAC] THEN
  SUBGOAL_THEN `c<LENGTH(source_motivePositions slots)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_MOTIVE_POSITIONS_FILTER] THEN MATCH_MP_TAC LTE_TRANS THEN
    EXISTS_TAC `LENGTH(FILTER(\j. source_isMotive(source_getDefault slots j source_defaultSlot))(list_of_seq(\j:num. j)s))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FILTER_SEQUENCE_COUNT_MONO THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ABBREV_TAC `i=EL c(source_motivePositions slots)` THEN
  SUBGOAL_THEN `source_motiveSlot(SourceClassRead slots [])c=SOME i` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_MOTIVE_SLOT;SOURCE_READ_SLOTS;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`SourceClassRead slots []`;`c:num`;`i:num`]SOURCE_MOTIVE_SLOT_RANK) THEN
  ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `i<s` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `s<=i` ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LT];ALL_TAC] THEN
  MP_TAC(SPECL[`i:num`;`\j. source_isMotive(source_getDefault slots j source_defaultSlot)`;`s:num`]SOURCE_FILTER_SEQUENCE_COUNT_MONO) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LTE_TRANS;LT_REFL]);;
let SOURCE_RECURSIVE_MINOR_TARGET_PRIOR = prove
 (`!slots s c ctor ihs q. source_recursiveSlotsOrdered 0 slots /\
   source_nthOption slots s=SOME(SourceMinor c ctor ihs) /\ MEM q ihs ==>
   ?i. source_motiveSlot(SourceClassRead slots [])(SND q)=SOME i /\ i<s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_MOTIVE_BEFORE_PREFIX THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LT_IMP_LE];ALL_TAC] THEN
  MP_TAC(SPECL[`slots:source_class_slot list`;`0`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]
    SOURCE_RECURSIVE_ORDERED_MINOR_PREFIX) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_RECURSIVE_MINOR_TARGET_RANGE = prove
 (`!g s c ctor ihs q. source_recursiveSlotsOrdered 0(source_genSlots g) /\
   source_nthOption(source_genSlots g)s=SOME(SourceMinor c ctor ihs) /\ MEM q ihs ==>
   source_fvarRange(source_motVar g(SND q))<=source_genNumParams g+s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_genSlots g`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`;`q:num#num`]
    SOURCE_RECURSIVE_MINOR_TARGET_PRIOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_MOT_VAR;SOURCE_SLOT_VAR;SOURCE_FVARRANGE] THEN
  ASM_REWRITE_TAC[GSYM ADD_SUC;LE_ADD_LCANCEL;LE_SUC_LT;LT_ADD_LCANCEL]);;
let source_recursive_motive_prior_theorems=[
 "SOURCE_MOTIVE_BEFORE_PREFIX",SOURCE_MOTIVE_BEFORE_PREFIX;
 "SOURCE_RECURSIVE_MINOR_TARGET_PRIOR",SOURCE_RECURSIVE_MINOR_TARGET_PRIOR;
 "SOURCE_RECURSIVE_MINOR_TARGET_RANGE",SOURCE_RECURSIVE_MINOR_TARGET_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE MOTIVE PRIOR VERIFIED] %s\n%!" name)source_recursive_motive_prior_theorems;;
