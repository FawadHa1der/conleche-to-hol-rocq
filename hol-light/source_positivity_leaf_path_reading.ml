(* Read the actual product-opening path as a telescope ending at its
   recorded leaf; applications along that telescope reach the same leaf. *)
open Con_leche;;
open Source_positivity_field_leaf;;
open Source_checked_prefix_frames;;
open Source_telescope_read;;
open Source_minor_values;;
let SOURCE_POS_LEAF_PATH_READING = prove
 (`!ctx prog d nf leafDepth leaf. source_posLeafPath ctx prog d nf leafDepth leaf ==>
   source_fvarRange nf<=d ==>
   ?tele. leafDepth=d+LENGTH tele /\ source_fvarRange leaf<=leafDepth /\
    source_readAt d nf=source_mkPis tele(source_readAt leafDepth leaf)`,
  MATCH_MP_TAC SOURCE_POS_LEAF_PATH_INDUCT THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `[]:kexpr list` THEN
    ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES;SOURCE_MK_PIS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_fvarRange nb<=SUC d` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_ABSTRACT_RANGE_INVERSE THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check(is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `CONS(source_readAt d A)tele` THEN
    ASM_SIMP_TAC[SOURCE_READ_ABSTRACT_PI;SOURCE_MK_PIS;LENGTH;ADD_CLAUSES]]);;
let SOURCE_POS_LEAF_PATH_APPLICATION = prove
 (`!S cval env phi ctx prog d nf leafDepth leaf rho f.
   SetTheory S /\ source_posLeafPath ctx prog d nf leafDepth leaf /\ source_fvarRange nf<=d /\
   st_mem S f(interp S cval env(source_readAt d nf)phi rho) ==>
   ?tele. leafDepth=d+LENGTH tele /\ source_fvarRange leaf<=leafDepth /\
    source_readAt d nf=source_mkPis tele(source_readAt leafDepth leaf) /\
    (!xs. source_spineFit S cval env phi rho tele xs ==>
     st_mem S(spine_apps S f xs)(interp S cval env(source_readAt leafDepth leaf)phi(source_consValues xs rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`]
   SOURCE_POS_LEAF_PATH_READING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list` STRIP_ASSUME_TAC) THEN EXISTS_TAC `tele:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_MK_PIS_APPLY_MEMBER THEN
  EXISTS_TAC `tele:kexpr list` THEN ASM_MESON_TAC[]);;
let source_positivity_leaf_path_reading_theorems=[
 "SOURCE_POS_LEAF_PATH_READING",SOURCE_POS_LEAF_PATH_READING;
 "SOURCE_POS_LEAF_PATH_APPLICATION",SOURCE_POS_LEAF_PATH_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY LEAF PATH READING VERIFIED] %s\n%!" name)source_positivity_leaf_path_reading_theorems;;
