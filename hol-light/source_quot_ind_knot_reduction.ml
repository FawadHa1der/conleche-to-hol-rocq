(* Arbitrary-major Quot.ind reduction: the result is proposition-valued;
   actual preparation still proves the output frame and leaf provenance. *)
open Con_leche;;
open Source_major_noneta;;
open Source_argument_certified;;
open Source_quot_ind_prepared_execution;;
open Source_quot_reduction;;
let SOURCE_QUOT_IND_MAJOR_RED = prove
 (`!S cval env phi d u A R motive f major prepared. QuotInterpretation S env cval /\
   source_redClaim S cval env phi d major prepared ==>
   source_redClaim S cval env phi d(mkAppN(EConst quotIndName[u])[A;R;motive;f;major])
    (mkAppN(EConst quotIndName[u])[A;R;motive;f;prepared])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[mkAppN] THEN
  MATCH_MP_TAC SOURCE_RED_ARGUMENT_CERTIFIED THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `rho:num->V`;`d:num`;`u:klevel`;`[A:kexpr;R;motive;f;major]`]SOURCE_QUOT_IND_SPINE_POINT) THEN
  ASM_REWRITE_TAC[mkAppN]);;
let SOURCE_QUOT_IND_RED_ANY = prove
 (`!S cval env phi d u us A R motive f A' R' a. QuotInterpretation S env cval ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst quotIndName [u]) [A;R;motive;f;mkAppN (EConst quotMkName us) [A';R';a]])
      (mkAppN (source_instantiateLevels [uParamName] [u] source_quotIndRhs) [A;R;motive;f;a])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d R /\ source_frame d motive /\ source_frame d f /\ source_frame d a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN; ALL]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPEC `u:klevel` SOURCE_QUOT_IND_RHS_INSTANTIATED) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN; ALL] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; mkAppN; SOURCE_FVARLEAVES; SOURCE_ZERO_RANGE_LEAVES; APPEND; MEM_APPEND; MEM] THEN MESON_TAC[];
    ASM_SIMP_TAC[SOURCE_QUOT_IND_SPINE_POINT]]);;
let SOURCE_QUOT_IND_KNOT_RUN_SOUND = prove
 (`!S cval env phi coreMode mode limit fuel d u A R motive f major out.
   SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\ source_verifiedChecks mode /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_runIota mode(source_pureKnot coreMode fuel)env d
    (mkAppN(EConst quotIndName[u])[A;R;motive;f;major])=INR(SOME out) ==>
   source_redClaim S cval env phi d(mkAppN(EConst quotIndName[u])[A;R;motive;f;major])out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env quotIndName=SOME q_indRaw /\ Env_find env quotMkName=SOME q_mkRaw`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[QUOT_INTERPRETATION];ALL_TAC] THEN
  UNDISCH_TAC `source_runIota mode(source_pureKnot coreMode fuel)env d
    (mkAppN(EConst quotIndName[u])[A;R;motive;f;major])=INR(SOME out)` THEN
  ASM_SIMP_TAC[SOURCE_QUOT_IND_MAJOR_DECOMPOSE;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d major prepared` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `coreMode:source_mode`;`mode:source_mode`;`limit:num`;`fuel:num`;`d:num`;`quotIndName`;`[source_quotIndRule]`;
      `major:kexpr`;`prepared:kexpr`]SOURCE_PREPARE_NONETA_KNOT) THEN
    ASM_REWRITE_TAC[SOURCE_QUOT_IND_RULE_METADATA];ALL_TAC] THEN
  MP_TAC(SPECL[`mode:source_mode`;`source_pureKnot coreMode fuel`;`env:kenv`;`d:num`;`u:klevel`;
    `A:kexpr`;`R:kexpr`;`motive:kexpr`;`f:kexpr`;`major:kexpr`;`prepared:kexpr`;`out:kexpr`]SOURCE_QUOT_IND_PREPARED_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `A':kexpr`
    (X_CHOOSE_THEN `R':kexpr`(X_CHOOSE_THEN `a:kexpr` STRIP_ASSUME_TAC)))) THEN
  UNDISCH_TAC `prepared=mkAppN(EConst quotMkName us)[A';R';a]` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `out=mkAppN(source_instantiateLevels[uParamName][u]source_quotIndRhs)[A;R;motive;f;a]` THEN
  DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN
  EXISTS_TAC `mkAppN(EConst quotIndName[u])[A;R;motive;f;mkAppN(EConst quotMkName us)[A';R';a]]` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_QUOT_IND_MAJOR_RED THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_QUOT_IND_RED_ANY THEN ASM_REWRITE_TAC[]]);;
let source_quot_ind_knot_reduction_theorems = [
 "SOURCE_QUOT_IND_MAJOR_RED",SOURCE_QUOT_IND_MAJOR_RED;
 "SOURCE_QUOT_IND_RED_ANY",SOURCE_QUOT_IND_RED_ANY;
 "SOURCE_QUOT_IND_KNOT_RUN_SOUND",SOURCE_QUOT_IND_KNOT_RUN_SOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE QUOT IND KNOT VERIFIED] %s\n%!" name)source_quot_ind_knot_reduction_theorems;;
