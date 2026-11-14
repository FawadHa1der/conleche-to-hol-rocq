(* The actual motive selector, including its source default, always selects
   a framed prefix variable once a nonempty generated prefix is present. *)
open Con_leche;;
open Source_prefix_entries;;
let SOURCE_MOTIVE_SLOT_BOUND = prove
 (`!rd c s. source_motiveSlot rd c=SOME s ==> s<LENGTH(source_readSlots rd)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MOTIVE_SLOT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM s(source_motivePositions(source_readSlots rd))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `MEM s(list_of_seq(\i:num. i)(LENGTH(source_readSlots rd)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MOTIVE_POSITIONS;MEM_FILTER];ALL_TAC] THEN
  UNDISCH_TAC `MEM s(list_of_seq(\i:num. i)(LENGTH(source_readSlots rd)))` THEN
  REWRITE_TAC[MEM_EXISTS_EL;LENGTH_LIST_OF_SEQ] THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[EL_LIST_OF_SEQ]);;
let SOURCE_SLOT_FRAME = prove
 (`!g s d. source_frame d(source_slotVar g s) <=> source_genNumParams g+s<d`,
  SIMP_TAC[SOURCE_SLOT_VAR;SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM;PAIR_EQ]);;
let SOURCE_MOTIVE_PREFIX_FRAME = prove
 (`!g c. 0<LENGTH(source_genSlots g) ==>
   source_frame(source_genNumParams g+LENGTH(source_genSlots g))(source_motVar g c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_MOT_VAR] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a:num` ASSUME_TAC)(ISPEC `source_motiveSlot(SourceClassRead(source_genSlots g)[])c`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_SLOT_FRAME;LT_ADD_LCANCEL] THEN
  MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`a:num`]SOURCE_MOTIVE_SLOT_BOUND) THEN ASM_REWRITE_TAC[SOURCE_READ_SLOTS]);;
let SOURCE_GENERATED_MOTIVE_FRAME = prove
 (`!g pre c. source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   0<LENGTH(source_genSlots g) ==> source_frame(LENGTH pre)(source_motVar g c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_MOTIVE_PREFIX_FRAME THEN ASM_REWRITE_TAC[]);;
let source_motive_frames_theorems=[
 "SOURCE_MOTIVE_SLOT_BOUND",SOURCE_MOTIVE_SLOT_BOUND;
 "SOURCE_SLOT_FRAME",SOURCE_SLOT_FRAME;
 "SOURCE_MOTIVE_PREFIX_FRAME",SOURCE_MOTIVE_PREFIX_FRAME;
 "SOURCE_GENERATED_MOTIVE_FRAME",SOURCE_GENERATED_MOTIVE_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MOTIVE FRAMES VERIFIED] %s\n%!" name)source_motive_frames_theorems;;
