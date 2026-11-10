(* Actual Quot.lift execution on arbitrary majors, at every universe, uses
   bounded soundness of the actual recursive checker for preparation. *)
open Con_leche;;
open Source_major_noneta;;
open Source_quot_prepared_execution;;
open Source_quot_major;;
open Source_quot_any_levels;;
let SOURCE_QUOT_LIFT_KNOT_RUN_SOUND = prove
 (`!S cval env phi coreMode mode limit fuel d u v A R D f h major out.
   SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\
   Env_find env eqName=SOME eqCI /\ source_verifiedChecks mode /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_runIota mode(source_pureKnot coreMode fuel)env d
    (mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])=INR(SOME out) ==>
   source_redClaim S cval env phi d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env quotLiftName=SOME q_liftRaw /\ Env_find env quotMkName=SOME q_mkRaw`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[QUOT_INTERPRETATION];ALL_TAC] THEN
  UNDISCH_TAC `source_runIota mode(source_pureKnot coreMode fuel)env d
    (mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])=INR(SOME out)` THEN
  ASM_SIMP_TAC[SOURCE_QUOT_LIFT_MAJOR_DECOMPOSE;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d major prepared` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `coreMode:source_mode`;`mode:source_mode`;`limit:num`;`fuel:num`;`d:num`;`quotLiftName`;`[source_quotLiftRule]`;
      `major:kexpr`;`prepared:kexpr`]SOURCE_PREPARE_NONETA_KNOT) THEN
    ASM_REWRITE_TAC[SOURCE_QUOT_LIFT_RULE_METADATA];ALL_TAC] THEN
  MP_TAC(SPECL[`mode:source_mode`;`source_pureKnot coreMode fuel`;`env:kenv`;`d:num`;`u:klevel`;`v:klevel`;
    `A:kexpr`;`R:kexpr`;`D:kexpr`;`f:kexpr`;`h:kexpr`;`major:kexpr`;`prepared:kexpr`;`out:kexpr`]SOURCE_QUOT_LIFT_PREPARED_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `A':kexpr`
    (X_CHOOSE_THEN `R':kexpr`(X_CHOOSE_THEN `a:kexpr` STRIP_ASSUME_TAC)))) THEN
  UNDISCH_TAC `prepared=mkAppN(EConst quotMkName us)[A';R';a]` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `out=mkAppN(source_instantiateLevels[uParamName;vParamName][u;v]source_quotLiftRhs)[A;R;D;f;h;a]` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(!e ty. source_call_infer(source_pureKnot coreMode fuel)env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!x y. source_call_defeq(source_pureKnot coreMode fuel)env d x y=INR T ==> source_defeqClaim S cval env phi d x y)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RED_TRANS THEN
  EXISTS_TAC `mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;mkAppN(EConst quotMkName us)[A';R';a]]` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_QUOT_LIFT_MAJOR_RED THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot coreMode fuel`;`mode:source_mode`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_QUOT_LIFT_FIRE_RED_ANY THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_pureKnot coreMode fuel`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_QUOT_LIFT_FIRE_MAJOR]]);;
let ()=if hyp SOURCE_QUOT_LIFT_KNOT_RUN_SOUND<>[] then failwith "Open Quot.lift knot hypotheses" else
 Printf.printf "[SOURCE QUOT KNOT REDUCTION VERIFIED] SOURCE_QUOT_LIFT_KNOT_RUN_SOUND\n%!";;
