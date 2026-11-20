(* Coordinates of actual source group occurrences. The stack reverses the
   executed group order, while stored members retain their original order. *)
open Con_leche;;
open Source_stored_group_relation;;
let SOURCE_LFP_GROUP_ROW = new_definition
 `source_lfpGroupRow(grp:(kname#kexpr)list)i=
   source_getDefault grp(LENGTH grp-1-i)(NAnon,ESort LZero)`;;
let SOURCE_LFP_GROUP_COORDINATE = new_definition
 `source_lfpGroupCoordinate D grp i=source_lfpMember D(FST(source_lfpGroupRow grp i))`;;
let SOURCE_LFP_GROUP_FRAME = new_definition
 `source_lfpGroupFrame S D phi key grp rho X=
   source_consValues(source_lfpGroupValues S D phi(key rho)X grp)rho`;;
let SOURCE_LFP_GROUP_ROW_FOUND = prove
 (`!grp:(kname#kexpr)list. !i. i<LENGTH grp ==>
   source_nthOption grp(LENGTH grp-1-i)=SOME(source_lfpGroupRow grp i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_LFP_GROUP_ROW;SOURCE_NTH_OPTION_RUN;SOURCE_GET_DEFAULT;SOURCE_LAST_INDEX_BOUND]);;
let SOURCE_LFP_GROUP_COORDINATE_AT = prove
 (`!D grp j p. source_nthOption grp j=SOME p ==>
   source_lfpGroupCoordinate D grp(LENGTH grp-1-j)=source_lfpMember D(FST p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_LFP_GROUP_COORDINATE;SOURCE_LFP_GROUP_ROW;SOURCE_HOLE_REVERSE_INDEX;SOURCE_GET_DEFAULT]);;
let SOURCE_LFP_GROUP_COORDINATE_BOUND = prove
 (`!D grp i. i<LENGTH grp /\ (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) ==>
   source_lfpGroupCoordinate D grp i<source_lfpMembers D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_COORDINATE] THEN
  SUBGOAL_THEN `MEM(FST(source_lfpGroupRow grp i))(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `source_lfpGroupRow grp i` THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_LFP_GROUP_ROW_FOUND;SOURCE_NTH_OPTION_RUN;MEM_EL];
    ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED]]);;
let SOURCE_LFP_GROUP_FRAME_FRESH = prove
 (`!S D phi key grp rho X i. i<LENGTH grp ==>
   source_lfpGroupFrame S D phi key grp rho X i=source_lfpHole S D phi(key rho)X(source_lfpGroupCoordinate D grp i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`(key:(num->V)->num->V)rho`;`X:num->V`;
    `grp:(kname#kexpr)list`;`rho:num->V`;`LENGTH(grp:(kname#kexpr)list)-1-i`;`source_lfpGroupRow grp i`]
    SOURCE_LFP_GROUP_VALUE_AT) THEN
  ASM_SIMP_TAC[SOURCE_LFP_GROUP_ROW_FOUND;SOURCE_HOLE_REVERSE_INDEX;SOURCE_LFP_GROUP_FRAME;SOURCE_LFP_GROUP_COORDINATE]);;
let SOURCE_LFP_GROUP_FRAME_OUTER = prove
 (`!S D phi key grp rho X i. LENGTH grp<=i ==>
   source_lfpGroupFrame S D phi key grp rho X i=rho(i-LENGTH grp)`,
  SIMP_TAC[SOURCE_LFP_GROUP_FRAME;SOURCE_LFP_GROUP_VALUES_OUTER]);;
let SOURCE_LFP_GROUP_OCCURRENCE_OUTER = prove
 (`!D grp q i n. source_lfpGroupOccurrence D grp q i n /\ LENGTH grp<=i ==> q(i-LENGTH grp)n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_OCCURRENCE] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_LAST_INDEX_BOUND;NOT_LT]);;
let SOURCE_LFP_GROUP_OCCURRENCE_FRESH = prove
 (`!D grp q i n. source_lfpGroupOccurrence D grp q i n /\ i<LENGTH grp ==>
   n=LENGTH(source_lfpIndices D(source_lfpGroupCoordinate D grp i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_OCCURRENCE] THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LFP_GROUP_COORDINATE_AT];ASM_MESON_TAC[NOT_LT]]);;
let source_stored_group_slots_theorems=[
 "SOURCE_LFP_GROUP_ROW_FOUND",SOURCE_LFP_GROUP_ROW_FOUND;
 "SOURCE_LFP_GROUP_COORDINATE_AT",SOURCE_LFP_GROUP_COORDINATE_AT;
 "SOURCE_LFP_GROUP_COORDINATE_BOUND",SOURCE_LFP_GROUP_COORDINATE_BOUND;
 "SOURCE_LFP_GROUP_FRAME_FRESH",SOURCE_LFP_GROUP_FRAME_FRESH;
 "SOURCE_LFP_GROUP_FRAME_OUTER",SOURCE_LFP_GROUP_FRAME_OUTER;
 "SOURCE_LFP_GROUP_OCCURRENCE_OUTER",SOURCE_LFP_GROUP_OCCURRENCE_OUTER;
 "SOURCE_LFP_GROUP_OCCURRENCE_FRESH",SOURCE_LFP_GROUP_OCCURRENCE_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP SLOTS VERIFIED] %s\n%!" name)source_stored_group_slots_theorems;;
