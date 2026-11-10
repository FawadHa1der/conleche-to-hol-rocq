(* The general Nat-headed dispatcher obtains its universe and argument
   arities from the actual source run before applying the complete rule law. *)
open Con_leche;;
open Source_iota_facts;;
open Source_nat_prepared;;
open Source_nat_knot_reduction;;
let SOURCE_LEVEL_LIST_LENGTH_ONE = prove
 (`!us:klevel list. LENGTH us=1 <=> ?u. us=[u]`,
  REWRITE_TAC[ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let SOURCE_EXPR_LIST_LENGTH_FOUR = prove
 (`!xs:kexpr list. LENGTH xs=4 <=> ?a b c d. xs=[a;b;c;d]`,
  REWRITE_TAC[num_CONV `4`;num_CONV `3`;num_CONV `2`;ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let SOURCE_NAT_RUN_SHAPE = prove
 (`!mode calls env d e out us. Env_find env natRecName=SOME n_recRaw /\ getAppFn e=EConst natRecName us /\
   source_runIota mode calls env d e=INR(SOME out) ==>
   ?u m z s major. us=[u] /\ e=mkAppN(EConst natRecName[u])[m;z;s;major]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_runIota mode calls env d e=INR(SOME out)` THEN
  REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `levels:klevel list`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `mi:num`(X_CHOOSE_THEN `rp:num`(X_CHOOSE_THEN `rules:rec_rule list`
      (X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `c=natRecName /\ levels: klevel list=us` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=1 /\ LENGTH(getAppArgs e)=4` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find env natRecName=SOME(CIRec cv mi rp rules)` THEN
    ASM_REWRITE_TAC[n_recRaw;injectivity "option";injectivity "constant_info"] THEN
    DISCH_THEN(fun th->MAP_EVERY(SUBST_ALL_TAC o SYM)(CONJUNCTS th)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[cv_lparams;LENGTH]) THEN RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[cv_lparams;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  UNDISCH_TAC `LENGTH(us:klevel list)=1` THEN REWRITE_TAC[SOURCE_LEVEL_LIST_LENGTH_ONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:klevel` ASSUME_TAC) THEN
  UNDISCH_TAC `LENGTH(getAppArgs e)=4` THEN
  REWRITE_TAC[SOURCE_EXPR_LIST_LENGTH_FOUR] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:kexpr`(X_CHOOSE_THEN `z:kexpr`(X_CHOOSE_THEN `s:kexpr`
    (X_CHOOSE_THEN `major:kexpr` ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`u:klevel`;`m:kexpr`;`z:kexpr`;`s:kexpr`;`major:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `e:kexpr`MKAPPN_GETAPP) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_NAT_DISPATCH_SOUND = prove
 (`!S cval env phi mode fuel d e out us. SetTheory S /\ GradedEnvModel S env cval /\
   NatInterpretation S env cval /\ source_verifiedChecks mode /\
   (!n. n<=fuel ==> source_callsSound S cval env phi(source_pureKnot mode n)) /\
   getAppFn e=EConst natRecName us /\ source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==>
   source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`source_pureKnot mode fuel`;`env:kenv`;`d:num`;`e:kexpr`;`out:kexpr`;`us:klevel list`]
    SOURCE_NAT_RUN_SHAPE) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[NatInterpretation];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `m:kexpr`(X_CHOOSE_THEN `z:kexpr`
    (X_CHOOSE_THEN `s:kexpr`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NAT_KNOT_RUN_SOUND THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`mode:source_mode`;`fuel:num`;`fuel:num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[]);;
let source_nat_dispatch_theorems = [
 "SOURCE_LEVEL_LIST_LENGTH_ONE",SOURCE_LEVEL_LIST_LENGTH_ONE;
 "SOURCE_EXPR_LIST_LENGTH_FOUR",SOURCE_EXPR_LIST_LENGTH_FOUR;
 "SOURCE_NAT_RUN_SHAPE",SOURCE_NAT_RUN_SHAPE;
 "SOURCE_NAT_DISPATCH_SOUND",SOURCE_NAT_DISPATCH_SOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NAT DISPATCH VERIFIED] %s\n%!" name)source_nat_dispatch_theorems;;
