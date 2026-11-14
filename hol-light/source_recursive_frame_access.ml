(* A cached container's accessibility can be read below the current field
   binders.  This moves actual occurrence witnesses and the retained syntax,
   rather than assuming a new checker interpretation at the truncated frame. *)
open Con_leche;;
open Source_recursive_frame_shift;;
let SOURCE_FIELD_ACC_OCC_MONO = prove
 (`!S cval env phi w q q' r bound e.
   (!i n. q i n ==> q' i n) /\ source_fieldAcc S cval env phi w q r bound e ==>
   source_fieldAcc S cval env phi w q' r bound e`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2(LABEL_TAC "admit")(LABEL_TAC "access")) THEN
  REWRITE_TAC[SOURCE_FIELD_ACC] THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN DISCH_TAC THEN
  X_GEN_TAC `x:V` THEN STRIP_TAC THEN
  USE_THEN "access"(MP_TAC o REWRITE_RULE[SOURCE_FIELD_ACC]) THEN
  DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho0:num->V`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN DISCH_THEN(MP_TAC o SPEC `x:V`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V list#V`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:V` THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_OCC_ADM] THEN USE_THEN "admit" MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_OCC_ADM];
    ASM_MESON_TAC[]]);;

let SOURCE_FIELD_ACC_DROP = prove
 (`!S cval env phi w q r bound e n.
   source_fieldAcc S cval env phi w q(source_dropRel n r)bound e ==>
   source_fieldAcc S cval env phi w(source_raiseOccurrence n q)r
     (\rho. bound(source_dropFrame n rho))(liftN n 0 e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIELD_ACC;INTERP_LIFTN;GSYM SOURCE_DROP_FRAME_SHIFT] THEN
  DISCH_THEN(LABEL_TAC "access_below") THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN DISCH_TAC THEN
  X_GEN_TAC `x:V` THEN STRIP_TAC THEN
  USE_THEN "access_below"(MP_TAC o SPECL[`source_dropFrame n rho`;`source_dropFrame n rho0`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_DROP_REL_PAIR];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:V`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "transfer_below"))))) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`\j:V. source_liftOccurrence n(g j)`] THEN
  ASM_REWRITE_TAC[SOURCE_OCC_ADM_RAISE;GSYM SOURCE_OCC_HOLDS_DROP] THEN
    X_GEN_TAC `rho':num->V` THEN STRIP_TAC THEN
    USE_THEN "transfer_below"(MATCH_MP_TAC o SPEC `source_dropFrame n rho'`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_DROP_REL_PAIR]);;
let SOURCE_FIELD_SIZE_DROP = prove
 (`!S w r bound n. source_fieldSize S w(source_dropRel n r)bound ==>
   source_fieldSize S w r(\rho. bound(source_dropFrame n rho))`,
  REWRITE_TAC[SOURCE_FIELD_SIZE] THEN MESON_TAC[SOURCE_DROP_REL_PAIR]);;
let SOURCE_FIELD_PT_DROP = prove
 (`!S cval env phi r e n. source_fieldPt S cval env phi(source_dropRel n r)e ==>
   source_fieldPt S cval env phi r(liftN n 0 e)`,
  REWRITE_TAC[SOURCE_FIELD_PT;INTERP_LIFTN;GSYM SOURCE_DROP_FRAME_SHIFT] THEN MESON_TAC[SOURCE_DROP_REL_PAIR]);;
let SOURCE_RETAINED_READING_DROP = prove
 (`!S cval env phi d n e rho. source_frame d e ==>
   interp S cval env(source_readAt(d+n)e)phi rho=
   interp S cval env(source_readAt d e)phi(source_dropFrame n rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_ADD;LE_0;SOURCE_WSCOPED_RANGE;
    INTERP_LIFTN;SOURCE_DROP_FRAME_SHIFT]);;
let SOURCE_RETAINED_ACCESS_DROP = prove
 (`!S cval env phi w ctx prog r bound d n e.
   source_frame d e /\
   source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog d)(source_dropRel n r)bound(source_readAt d e) ==>
   source_fieldAcc S cval env phi w(source_closedOccurrence ctx prog(d+n))r
    (\rho. bound(source_dropFrame n rho))(source_readAt(d+n)e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt(d+n)e=liftN n 0(source_readAt d e)` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_ADD THEN
    ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE;LE_REFL];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FIELD_ACC_OCC_MONO THEN
  EXISTS_TAC `source_raiseOccurrence n(source_closedOccurrence ctx prog d)` THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RAISE_OCCURRENCE] THEN MESON_TAC[SOURCE_CLOSED_OCCURRENCE_ADD];
    MATCH_MP_TAC SOURCE_FIELD_ACC_DROP THEN ASM_REWRITE_TAC[]]);;
let source_recursive_frame_access_theorems = [
 "SOURCE_FIELD_ACC_OCC_MONO",SOURCE_FIELD_ACC_OCC_MONO;
 "SOURCE_FIELD_ACC_DROP",SOURCE_FIELD_ACC_DROP;
 "SOURCE_FIELD_SIZE_DROP",SOURCE_FIELD_SIZE_DROP;
 "SOURCE_FIELD_PT_DROP",SOURCE_FIELD_PT_DROP;
 "SOURCE_RETAINED_READING_DROP",SOURCE_RETAINED_READING_DROP;
 "SOURCE_RETAINED_ACCESS_DROP",SOURCE_RETAINED_ACCESS_DROP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE FRAME ACCESS VERIFIED] %s\n%!" name)source_recursive_frame_access_theorems;;
