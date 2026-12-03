(* The source used-later bit identifies exactly the earlier raw slots that
   a selected field may inspect. Other earlier field values may be changed. *)
open Con_leche;;
open Source_defeq_body;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_hole_frames;;
open Source_hole_assignments;;
open Source_hole_closing;;
open Source_identity_reduction;;
open Source_prefix_values;;
open Source_recursive_unused_fields;;
open Source_projection_unused_reading;;
let SOURCE_PROJECTION_USED_LATER_OFFSET = prove
 (`!cty np j. source_structUsedLater cty np j <=> source_structUsedLater cty 0(np+j)`,
  REWRITE_TAC[SOURCE_STRUCT_USED_LATER;ADD_CLAUSES;ADD_ASSOC]);;
let ()=print_endline "[USED PREFIX DIAGNOSTIC] offset closed";;
let SOURCE_PROJECTION_RAW_FIELD_UNUSED = prove
 (`!fs body np i raw j. source_nthOption fs(np+i)=SOME raw /\ j<i /\
   ~source_structUsedLater(source_mkPis fs body)np j ==>
   ~source_hasLooseBVar(i-1-j)raw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`body:kexpr`;`np+j`;`np+i`;`raw:kexpr`]SOURCE_USED_LATER_FIELD) THEN
  ASM_REWRITE_TAC[LT_ADD_LCANCEL;GSYM SOURCE_PROJECTION_USED_LATER_OFFSET] THEN
  SUBGOAL_THEN `(np+i)-1-(np+j)=i-1-j` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_SUB_ASSOC] THEN
    SUBGOAL_THEN `1+(np+j)=np+(1+j)` SUBST1_TAC THENL
     [MESON_TAC[ADD_ASSOC;ADD_SYM];REWRITE_TAC[SUB_ADD_LCANCEL]];
    REWRITE_TAC[]]);;
let ()=print_endline "[USED PREFIX DIAGNOSTIC] unused field closed";;
let SOURCE_PROJECTION_RAW_FIELD_NO_HOLES = prove
 (`!fs body np i raw. source_nthOption fs(np+i)=SOME raw /\ ~source_hasFvar raw ==>
   source_noHoles(\k. ?j. j<i /\ ~source_structUsedLater(source_mkPis fs body)np j /\ k=i-1-j)raw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RAW_UNUSED_NO_HOLES THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_PROJECTION_RAW_FIELD_UNUSED]);;
let ()=print_endline "[USED PREFIX DIAGNOSTIC] no-holes closed";;
let SOURCE_PROJECTION_VALUES_BELOW = prove
 (`!xs:V list. !rho k. k<LENGTH xs ==>
   source_consValues xs rho k=EL(LENGTH xs-1-k)xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`xs:V list`;`rho:num->V`;`LENGTH(xs:V list)-1-k`]SOURCE_CONS_VALUES_INDEX) THEN
  ASM_SIMP_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX]);;
let ()=print_endline "[USED PREFIX DIAGNOSTIC] values below closed";;
let SOURCE_PROJECTION_USED_PREFIX_AGREE = prove
 (`!xs ys i used rho. LENGTH(xs:V list)=i /\ LENGTH(ys:V list)=i /\
   (!j. j<i /\ used j ==> EL j xs=EL j ys) ==>
   source_agreeOff(\k. ?j. j<i /\ ~used j /\ k=i-1-j)(source_consValues xs rho)(source_consValues ys rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_agreeOff(\k. k<i)(source_consValues xs rho)(source_consValues ys rho)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`xs:V list`;`ys:V list`;`0`;`rho:num->V`;`rho:num->V`]SOURCE_CONS_VALUES_PREFIX) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;SOURCE_AGREE_OFF];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_AGREE_OFF] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_CASES_TAC `k:num<i` THENL
   [SUBGOAL_THEN `(used:num->bool)(i-1-k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_PROJECTION_VALUES_BELOW] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[SOURCE_LAST_INDEX_BOUND];
    UNDISCH_TAC `source_agreeOff(\k. k<i)(source_consValues xs rho)(source_consValues ys rho)` THEN
    REWRITE_TAC[SOURCE_AGREE_OFF] THEN DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]]);;
let ()=print_endline "[USED PREFIX DIAGNOSTIC] prefix agreement closed";;
let SOURCE_PROJECTION_RAW_USED_READING = prove
 (`!S cval env phi fs body np i raw xs ys rho.
   source_nthOption fs(np+i)=SOME raw /\ ~source_hasFvar raw /\
   LENGTH(xs:V list)=i /\ LENGTH(ys:V list)=i /\
   (!j. j<i /\ source_structUsedLater(source_mkPis fs body)np j ==> EL j xs=EL j ys) ==>
   interp S cval env raw phi(source_consValues xs rho)=interp S cval env raw phi(source_consValues ys rho) /\
   (GradedDenoted S cval env raw phi(source_consValues xs rho) <=>
    GradedDenoted S cval env raw phi(source_consValues ys rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_noHoles(\k. ?j. j<i /\ ~source_structUsedLater(source_mkPis fs body)np j /\ k=i-1-j)raw`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_RAW_FIELD_NO_HOLES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_agreeOff(\k. ?j. j<i /\ ~source_structUsedLater(source_mkPis fs body)np j /\ k=i-1-j)
    (source_consValues xs rho)(source_consValues ys rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_USED_PREFIX_AGREE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_NO_HOLES_READING;MATCH_MP_TAC SOURCE_NO_HOLES_GRADED] THEN
  EXISTS_TAC `\k. ?j. j<i /\ ~source_structUsedLater(source_mkPis fs body)np j /\ k=i-1-j` THEN ASM_REWRITE_TAC[]);;
let source_projection_used_prefix_theorems=[
 "SOURCE_PROJECTION_USED_LATER_OFFSET",SOURCE_PROJECTION_USED_LATER_OFFSET;
 "SOURCE_PROJECTION_RAW_FIELD_UNUSED",SOURCE_PROJECTION_RAW_FIELD_UNUSED;
 "SOURCE_PROJECTION_RAW_FIELD_NO_HOLES",SOURCE_PROJECTION_RAW_FIELD_NO_HOLES;
 "SOURCE_PROJECTION_VALUES_BELOW",SOURCE_PROJECTION_VALUES_BELOW;
 "SOURCE_PROJECTION_USED_PREFIX_AGREE",SOURCE_PROJECTION_USED_PREFIX_AGREE;
 "SOURCE_PROJECTION_RAW_USED_READING",SOURCE_PROJECTION_RAW_USED_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION USED PREFIX VERIFIED] %s\n%!" name)source_projection_used_prefix_theorems;;
