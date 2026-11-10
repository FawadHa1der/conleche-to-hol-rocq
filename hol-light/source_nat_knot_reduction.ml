(* Complete Nat firing with arbitrary major preparation and bounded actual
   mutual-knot hypotheses, including both source verification modes. *)
open Con_leche;;
open Source_major_noneta;;
open Source_nat_prepared;;
open Source_nat_major;;
open Source_nat_ctor_levels;;
let SOURCE_NAT_KNOT_RUN_SOUND = prove
 (`!S cval env phi coreMode mode limit fuel d u m z s major out.
   SetTheory S /\ GradedEnvModel S env cval /\ NatInterpretation S env cval /\ source_verifiedChecks mode /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_runIota mode(source_pureKnot coreMode fuel)env d
     (mkAppN(EConst natRecName[u])[m;z;s;major])=INR(SOME out) ==>
   source_redClaim S cval env phi d(mkAppN(EConst natRecName[u])[m;z;s;major])out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env natZeroName=SOME n_zeroRaw /\ Env_find env natSuccName=SOME n_succRaw /\
    Env_find env natRecName=SOME n_recRaw` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NatInterpretation];ALL_TAC] THEN
  MP_TAC(SPECL[`mode:source_mode`;`source_pureKnot coreMode fuel`;`env:kenv`;`d:num`;`u:klevel`;
    `m:kexpr`;`z:kexpr`;`s:kexpr`;`major:kexpr`;`out:kexpr`]SOURCE_NAT_RUN_PREPARED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `prepared:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d major prepared` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `coreMode:source_mode`;`mode:source_mode`;`limit:num`;`fuel:num`;`d:num`;`natRecName`;`nat_storedRules`;
      `major:kexpr`;`prepared:kexpr`]SOURCE_PREPARE_NONETA_KNOT) THEN
    ASM_REWRITE_TAC[SOURCE_NAT_RULE_METADATA];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `mkAppN(EConst natRecName[u])[m;z;s;prepared]` THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_NAT_MAJOR_RED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th->if is_disj(concl th) then
    (DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)th) else failwith "prepared constructors") THEN
  ASM_REWRITE_TAC[] THENL [MATCH_MP_TAC SOURCE_NAT_ZERO_ANY_RED;MATCH_MP_TAC SOURCE_NAT_SUCC_ANY_RED] THEN ASM_REWRITE_TAC[]);;
let ()=if hyp SOURCE_NAT_KNOT_RUN_SOUND<>[] then failwith "Open Nat knot hypotheses" else
 Printf.printf "[SOURCE NAT KNOT REDUCTION VERIFIED] SOURCE_NAT_KNOT_RUN_SOUND\n%!";;
