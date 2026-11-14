(* The motive selected by a minor is an earlier binder of the actual slot
   sequence, rather than merely an in-bounds entry of its motive filter. *)
open Con_leche;;
open Source_slot_prefix_count;;
let SOURCE_ORDERED_MINOR_MOTIVE_PRIOR = prove
 (`!slots s c ctor ihs. source_slotsOrdered 0 slots /\
   source_nthOption slots s=SOME(SourceMinor c ctor ihs) ==>
   ?i. source_motiveSlot(SourceClassRead slots [])c=SOME i /\ i<s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s<LENGTH(slots:source_class_slot list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `c<LENGTH(FILTER(\j. source_isMotive(source_getDefault slots j source_defaultSlot))(list_of_seq(\j:num. j)s))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_MOTIVE_PREFIX_COUNT;LT_IMP_LE] THEN
    MP_TAC(SPECL[`slots:source_class_slot list`;`0`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]SOURCE_ORDERED_MINOR_PREFIX) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `c<LENGTH(source_motivePositions slots)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_MOTIVE_POSITIONS_FILTER] THEN MATCH_MP_TAC LTE_TRANS THEN
    EXISTS_TAC `LENGTH(FILTER(\j. source_isMotive(source_getDefault slots j source_defaultSlot))(list_of_seq(\j:num. j)s))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FILTER_SEQUENCE_COUNT_MONO THEN ASM_SIMP_TAC[LT_IMP_LE];ALL_TAC] THEN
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
let SOURCE_ORDERED_MINOR_MOTVAR_RANGE = prove
 (`!g s c ctor ihs. source_slotsOrdered 0(source_genSlots g) /\
   source_nthOption(source_genSlots g)s=SOME(SourceMinor c ctor ihs) ==>
   source_fvarRange(source_motVar g c)<=source_genNumParams g+s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_genSlots g`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]SOURCE_ORDERED_MINOR_MOTIVE_PRIOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_MOT_VAR;SOURCE_SLOT_VAR;SOURCE_FVARRANGE] THEN
  ASM_REWRITE_TAC[GSYM ADD_SUC;LE_ADD_LCANCEL;LE_SUC_LT;LT_ADD_LCANCEL]);;
let source_slot_motive_prior_theorems=[
 "SOURCE_ORDERED_MINOR_MOTIVE_PRIOR",SOURCE_ORDERED_MINOR_MOTIVE_PRIOR;
 "SOURCE_ORDERED_MINOR_MOTVAR_RANGE",SOURCE_ORDERED_MINOR_MOTVAR_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SLOT MOTIVE PRIOR VERIFIED] %s\n%!" name)source_slot_motive_prior_theorems;;
