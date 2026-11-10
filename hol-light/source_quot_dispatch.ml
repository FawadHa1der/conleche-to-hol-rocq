(* General headed Quot dispatcher obtains arities from the actual source
   execution, then applies the arbitrary-major hereditary reduction laws. *)
open Con_leche;;
open Source_rec_dispatch;;
open Source_quot_knot_reduction;;
open Source_quot_ind_knot_reduction;;
let SOURCE_QUOT_LIFT_RUN_SHAPE = prove
 (`!mode calls env d e out us. Env_find env quotLiftName=SOME q_liftRaw /\ getAppFn e=EConst quotLiftName us /\
   source_runIota mode calls env d e=INR(SOME out) ==>
   ?u v A R D f h major. us=[u;v] /\ e=mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`env:kenv`;`d:num`;`e:kexpr`;`out:kexpr`;`quotLiftName`;
    `us:klevel list`;`toConstantVal q_liftRaw`;`5`;`5`;`[source_quotLiftRule]`]SOURCE_STORED_RECURSOR_ARITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_QUOT_LIFT_RULE;q_liftRaw;toConstantVal;HD];ALL_TAC] THEN
  REWRITE_TAC[q_liftRaw;toConstantVal;cv_lparams;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  UNDISCH_TAC `LENGTH(us:klevel list)=2` THEN REWRITE_TAC[SOURCE_LEVEL_LIST_LENGTH_TWO] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `v:klevel` ASSUME_TAC)) THEN
  UNDISCH_TAC `LENGTH(getAppArgs e)=6` THEN REWRITE_TAC[SOURCE_EXPR_LIST_LENGTH_SIX] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `R:kexpr`(X_CHOOSE_THEN `D:kexpr`(X_CHOOSE_THEN `f:kexpr`(X_CHOOSE_THEN `h:kexpr`(X_CHOOSE_THEN `major:kexpr`(ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC[`u:klevel`;`v:klevel`;`A:kexpr`;`R:kexpr`;`D:kexpr`;`f:kexpr`;`h:kexpr`;`major:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `e:kexpr`MKAPPN_GETAPP) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_QUOT_LIFT_DISPATCH_SOUND = prove
 (`!S cval env phi mode fuel d e out us. SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\
   Env_find env eqName=SOME eqCI /\ source_verifiedChecks mode /\
   (!n. n<=fuel ==> source_callsSound S cval env phi(source_pureKnot mode n)) /\
   getAppFn e=EConst quotLiftName us /\ source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==>
   source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`source_pureKnot mode fuel`;`env:kenv`;`d:num`;`e:kexpr`;`out:kexpr`;`us:klevel list`]
    SOURCE_QUOT_LIFT_RUN_SHAPE) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[QUOT_INTERPRETATION];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `v:klevel`(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `R:kexpr`(X_CHOOSE_THEN `D:kexpr`(X_CHOOSE_THEN `f:kexpr`(X_CHOOSE_THEN `h:kexpr`(X_CHOOSE_THEN `major:kexpr`(STRIP_ASSUME_TAC))))))))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_QUOT_LIFT_KNOT_RUN_SOUND THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`mode:source_mode`;`fuel:num`;`fuel:num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[]);;
let SOURCE_QUOT_IND_RUN_SHAPE = prove
 (`!mode calls env d e out us. Env_find env quotIndName=SOME q_indRaw /\ getAppFn e=EConst quotIndName us /\
   source_runIota mode calls env d e=INR(SOME out) ==>
   ?u A R motive f major. us=[u] /\ e=mkAppN(EConst quotIndName[u])[A;R;motive;f;major]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`env:kenv`;`d:num`;`e:kexpr`;`out:kexpr`;`quotIndName`;
    `us:klevel list`;`toConstantVal q_indRaw`;`4`;`4`;`[source_quotIndRule]`]SOURCE_STORED_RECURSOR_ARITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_QUOT_IND_RULE;q_indRaw;toConstantVal;HD];ALL_TAC] THEN
  REWRITE_TAC[q_indRaw;toConstantVal;cv_lparams;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN `?u:klevel. us=[u]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL];ALL_TAC] THEN
  UNDISCH_TAC `LENGTH(getAppArgs e)=5` THEN REWRITE_TAC[SOURCE_EXPR_LIST_LENGTH_FIVE] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `R:kexpr`(X_CHOOSE_THEN `motive:kexpr`(X_CHOOSE_THEN `f:kexpr`(X_CHOOSE_THEN `major:kexpr`(ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC[`u:klevel`;`A:kexpr`;`R:kexpr`;`motive:kexpr`;`f:kexpr`;`major:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `e:kexpr`MKAPPN_GETAPP) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_QUOT_IND_DISPATCH_SOUND = prove
 (`!S cval env phi mode fuel d e out us. SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\
   source_verifiedChecks mode /\
   (!n. n<=fuel ==> source_callsSound S cval env phi(source_pureKnot mode n)) /\
   getAppFn e=EConst quotIndName us /\ source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==>
   source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`source_pureKnot mode fuel`;`env:kenv`;`d:num`;`e:kexpr`;`out:kexpr`;`us:klevel list`]
    SOURCE_QUOT_IND_RUN_SHAPE) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[QUOT_INTERPRETATION];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `R:kexpr`(X_CHOOSE_THEN `motive:kexpr`(X_CHOOSE_THEN `f:kexpr`(X_CHOOSE_THEN `major:kexpr`(STRIP_ASSUME_TAC))))))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_QUOT_IND_KNOT_RUN_SOUND THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`mode:source_mode`;`fuel:num`;`fuel:num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[]);;
let source_quot_dispatch_theorems = [
 "SOURCE_QUOT_LIFT_RUN_SHAPE",SOURCE_QUOT_LIFT_RUN_SHAPE;
 "SOURCE_QUOT_LIFT_DISPATCH_SOUND",SOURCE_QUOT_LIFT_DISPATCH_SOUND;
 "SOURCE_QUOT_IND_RUN_SHAPE",SOURCE_QUOT_IND_RUN_SHAPE;
 "SOURCE_QUOT_IND_DISPATCH_SOUND",SOURCE_QUOT_IND_DISPATCH_SOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE QUOT DISPATCH VERIFIED] %s\n%!" name)source_quot_dispatch_theorems;;
