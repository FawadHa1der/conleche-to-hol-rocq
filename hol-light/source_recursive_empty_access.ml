(* Accessibility at an empty extension returns to the original root
   frame.  Every support item at an enclosing frame would inhabit empty,
   so the proof drops only actual root occurrences. *)
open Con_leche;;
open Source_recursive_empty_frames;;
open Source_recursive_root_occurrences;;
let SOURCE_FIELD_ACC_EMPTY_LOWER = prove
 (`!S cval env phi w q q' r bound e n. SetTheory S /\
   (!i arity. n<=i /\ q' i arity ==> q(i-n)arity) /\
   source_fieldAcc S cval env phi w q'(source_emptyRel S n r)bound(liftN n 0 e) ==>
   source_fieldAcc S cval env phi w q r(\rho. bound(source_emptyFrames S n rho))e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELD_ACC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN DISCH_TAC THEN
  X_GEN_TAC `x:V` THEN STRIP_TAC THEN
  UNDISCH_TAC `source_fieldAcc S cval env phi w q'(source_emptyRel S n r)bound(liftN n 0 e)` THEN
  REWRITE_TAC[SOURCE_FIELD_ACC;INTERP_LIFTN;GSYM SOURCE_DROP_FRAME_SHIFT] THEN
  DISCH_THEN(MP_TAC o SPECL[`source_emptyFrames S n rho`;`source_emptyFrames S n rho0`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_EMPTY_REL_PAIR];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_EMPTY_FRAMES_DROP] THEN DISCH_THEN(MP_TAC o SPEC `x:V`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "transfer_empty"))))) THEN
  SUBGOAL_THEN `!j. st_mem S j b ==> n<=FST((g:V->num#V list#V)j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_EMPTY_OCC_ABOVE];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`\j:V. source_lowerOccurrence n(g j)`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:V` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_OCC_ADM;SOURCE_LOWER_OCCURRENCE;FST;SND] THEN ASM_MESON_TAC[SOURCE_OCC_ADM];
      ASM_MESON_TAC[SOURCE_EMPTY_OCC_LOWER]];
    X_GEN_TAC `rho':num->V` THEN STRIP_TAC THEN
    USE_THEN "transfer_empty"(MP_TAC o SPEC `source_emptyFrames S n rho'`) THEN
    REWRITE_TAC[SOURCE_EMPTY_FRAMES_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_EMPTY_REL_PAIR];
      X_GEN_TAC `j:V` THEN DISCH_TAC THEN ASM_MESON_TAC[SOURCE_EMPTY_OCC_LOWER]]]);;
let SOURCE_FIELD_SIZE_EMPTY_LOWER = prove
 (`!S w r bound n. source_fieldSize S w(source_emptyRel S n r)bound ==>
   source_fieldSize S w r(\rho. bound(source_emptyFrames S n rho))`,
  REWRITE_TAC[SOURCE_FIELD_SIZE] THEN MESON_TAC[SOURCE_EMPTY_REL_PAIR]);;
let SOURCE_FIELD_PT_EMPTY_LOWER = prove
 (`!S cval env phi r e n. source_fieldPt S cval env phi(source_emptyRel S n r)(liftN n 0 e) ==>
   source_fieldPt S cval env phi r e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIELD_PT;INTERP_LIFTN;GSYM SOURCE_DROP_FRAME_SHIFT] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_emptyFrames S n rho`;`source_emptyFrames S n rho'`]) THEN
  REWRITE_TAC[SOURCE_EMPTY_FRAMES_DROP] THEN ASM_MESON_TAC[SOURCE_EMPTY_REL_PAIR]);;
let SOURCE_RETAINED_ACCESS_EMPTY_LOWER = prove
 (`!S cval env phi w ctx prog r bound e. SetTheory S /\ source_frame(source_hiAt ctx 0)e /\
   source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog)))
    (source_emptyRel S(LENGTH prog)r)bound(source_readAt(source_hiAt ctx(LENGTH prog))e) ==>
   source_fieldAcc S cval env phi w(source_closedOccurrence ctx [](source_hiAt ctx 0))r
    (\rho. bound(source_emptyFrames S(LENGTH prog)rho))(source_readAt(source_hiAt ctx 0)e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FIELD_ACC_EMPTY_LOWER THEN
  EXISTS_TAC `source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_OCCURRENCE_BASE_DROP];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))=source_hiAt ctx 0+LENGTH prog` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))e=liftN(LENGTH prog)0(source_readAt(source_hiAt ctx 0)e)`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_ADD THEN
    ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE;LE_REFL];
    ASM_MESON_TAC[]]);;
let source_recursive_empty_access_theorems = [
 "SOURCE_FIELD_ACC_EMPTY_LOWER",SOURCE_FIELD_ACC_EMPTY_LOWER;
 "SOURCE_FIELD_SIZE_EMPTY_LOWER",SOURCE_FIELD_SIZE_EMPTY_LOWER;
 "SOURCE_FIELD_PT_EMPTY_LOWER",SOURCE_FIELD_PT_EMPTY_LOWER;
 "SOURCE_RETAINED_ACCESS_EMPTY_LOWER",SOURCE_RETAINED_ACCESS_EMPTY_LOWER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE EMPTY ACCESS VERIFIED] %s\n%!" name)source_recursive_empty_access_theorems;;
