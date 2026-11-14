(* The actual U4 check on an open, normalized constructor is transferred to
   precisely the closed field list interpreted by the concrete operator. *)
open Con_leche;;
open Source_syntax;;
open Source_telescope_read;;
open Source_variable_context;;
open Source_recursive_unused_syntax;;
open Source_recursive_unused_fields;;
open Source_recursive_unused_reading;;
let SOURCE_U4_NORMAL_FIELD_UNUSED = prove
 (`!fs d body j l f. source_rawFieldFrames d fs /\ source_frame(d+LENGTH(fs:kexpr list))body /\
   j<l /\ source_nthOption fs l=SOME f /\
   ~source_structUsedLater(source_closeTelescope fs d body)0 j ==>
   ~source_hasLooseBVar(l-1-j)(source_readAt(d+l)f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_readFields d fs)l=SOME(source_readAt(d+l)f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READ_FIELDS_NTH];ALL_TAC] THEN
  SUBGOAL_THEN `SUC j<=LENGTH(source_readFields d fs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LT_TRANS;LE_SUC_LT];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d(source_closeTelescope fs d body)=
    source_mkPis(source_readFields d fs)(source_readAt(d+LENGTH(fs:kexpr list))body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READ_CLOSE_TELESCOPE];ALL_TAC] THEN
  MP_TAC(SPECL[`SUC j`;`source_readFields d fs`;`source_readAt(d+LENGTH(fs:kexpr list))body`]SOURCE_STRIP_MK_PIS_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THEN
  SUBGOAL_THEN `~source_structUsedLater(source_readAt d(source_closeTelescope fs d body))0 j` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_USED_LATER_CLOSE THEN MAP_EVERY EXISTS_TAC[`bs:kexpr list`;`rest:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readFields d fs`;`source_readAt(d+LENGTH(fs:kexpr list))body`;`j:num`;`l:num`;`source_readAt(d+l)f`]SOURCE_USED_LATER_FIELD) THEN
  ASM_MESON_TAC[]);;
let SOURCE_U4_NORMAL_FIELD_NO_HOLES = prove
 (`!fs d body j l f. source_rawFieldFrames d fs /\ source_frame(d+LENGTH(fs:kexpr list))body /\
   j<l /\ source_nthOption fs l=SOME f /\
   ~source_structUsedLater(source_closeTelescope fs d body)0 j ==>
   source_noHoles(\i. i=l-1-j)(source_readAt(d+l)f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_UNUSED_READING THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_U4_NORMAL_FIELD_UNUSED]);;
let SOURCE_U4_NORMAL_IGNORED = prove
 (`!fs d body ord l f. source_rawFieldFrames d fs /\ source_frame(d+LENGTH(fs:kexpr list))body /\
   source_nthOption fs l=SOME f /\
   (!j. j<l /\ ~ord j ==> ~source_structUsedLater(source_closeTelescope fs d body)0 j) ==>
   source_noHoles(\i. ?j. j<l /\ ~ord j /\ i=l-1-j)(source_readAt(d+l)f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_UNUSED_READING THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_U4_NORMAL_FIELD_UNUSED]);;
let source_recursive_unused_normal_theorems = [
 "SOURCE_U4_NORMAL_FIELD_UNUSED",SOURCE_U4_NORMAL_FIELD_UNUSED;
 "SOURCE_U4_NORMAL_FIELD_NO_HOLES",SOURCE_U4_NORMAL_FIELD_NO_HOLES;
 "SOURCE_U4_NORMAL_IGNORED",SOURCE_U4_NORMAL_IGNORED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE UNUSED NORMAL VERIFIED] %s\n%!" name)source_recursive_unused_normal_theorems;;
