(* Actual basis insertion establishes the primitive recursor model. Existing
   primitive packages are retained through the freshness-checked fold. *)
open Con_leche;;
open Source_basis_grading;;
open Source_builtin_recursors;;
open Source_basis_interpretations;;
let SOURCE_FIND_CONST_NAME = prove
 (`!cs c ci. find_const cs c=SOME ci ==> ci_name ci=c`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[find_const;distinctness "option"] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_LOOKUP_NAME = prove
 (`!env c ci. Env_find env c=SOME ci ==> ci_name ci=c`,
  REWRITE_TAC[ENV_FIND] THEN MESON_TAC[SOURCE_FIND_CONST_NAME]);;
let SOURCE_BASIS_RECURSOR_TAG = prove
 (`!kind ci. MEM ci(source_basisDeclarations kind) ==>
   (ci=e_recRaw /\ kind=BasisEq) \/ (ci=n_recRaw /\ kind=BasisNat) \/
   (ci=q_liftRaw /\ kind=BasisQuot) \/ (ci=q_indRaw /\ kind=BasisQuot) \/
   (!cv mi rp rules. ci=CIRec cv mi rp rules ==> rules=[])`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;MEM] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[eqCI;e_reflRaw;n_natRaw;n_zeroRaw;n_succRaw;emptyCI;falseCI;z_emptyRec;z_falseRec;z_recRaw;
   q_raw;q_mkRaw;q_soundRaw;distinctness "constant_info";injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_BASIS_OWN_EQ = prove
 (`!S env cval out. SetTheory S /\ source_checkBasis env BasisEq=INR out ==>
   EqInterpretation S out(source_basisReading BasisEq S cval)`,
  REWRITE_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_INSTALLED_EXACT;SOURCE_BASIS_READING] THEN
  MESON_TAC[EQ_INSTALLED_INTERPRETATION]);;
let SOURCE_BASIS_OWN_NAT = prove
 (`!S env cval out. source_checkBasis env BasisNat=INR out ==>
   NatInterpretation S out(source_basisReading BasisNat S cval)`,
  REWRITE_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_INSTALLED_EXACT;SOURCE_BASIS_READING] THEN
  MESON_TAC[NAT_INSTALLED_INTERPRETATION]);;
let SOURCE_BASIS_OWN_QUOT = prove
 (`!S env cval out. source_checkBasis env BasisQuot=INR out ==>
   QuotInterpretation S out(source_basisReading BasisQuot S cval) /\ Env_find out eqName=SOME eqCI`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `source_checkBasis env BasisQuot=INR out` THEN
    REWRITE_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_INSTALLED_EXACT;SOURCE_BASIS_READING] THEN
    MESON_TAC[QUOT_INSTALLED_INTERPRETATION];
    SUBGOAL_THEN `Env_find env eqName=SOME eqCI` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_PREREQUISITE];
      ASM_MESON_TAC[SOURCE_BASIS_OLD_LOOKUP;distinctness "option"]]]);;
let SOURCE_BASIS_NEW_RECURSOR = prove
 (`!kind S cval env out c cv mi rp rules. SetTheory S /\ source_checkBasis env kind=INR out /\
   Env_find out c=SOME(CIRec cv mi rp rules) /\ MEM(CIRec cv mi rp rules)(source_basisDeclarations kind) ==>
   rules=[] \/ (c=natRecName /\ NatInterpretation S out(source_basisReading kind S cval)) \/
   (c=eqRecName /\ EqInterpretation S out(source_basisReading kind S cval)) \/
   (c=quotLiftName /\ QuotInterpretation S out(source_basisReading kind S cval) /\ Env_find out eqName=SOME eqCI) \/
   (c=quotIndName /\ QuotInterpretation S out(source_basisReading kind S cval))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`kind:basis_kind`;`CIRec cv mi rp rules`]SOURCE_BASIS_RECURSOR_TAG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[SOURCE_LOOKUP_NAME;SOURCE_BASIS_NAMES;SOURCE_BASIS_OWN_EQ;SOURCE_BASIS_OWN_NAT;SOURCE_BASIS_OWN_QUOT]);;
let SOURCE_BUILTIN_RECURSORS_BASIS = prove
 (`!kind S cval env out. SetTheory S /\ source_builtinRecursors S cval env /\ source_checkBasis env kind=INR out ==>
   source_builtinRecursors S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_RECURSORS] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(CIRec cv mi rp rules)(source_basisDeclarations kind) \/ Env_find env c=SOME(CIRec cv mi rp rules)` DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_LOOKUP];
    ASM_MESON_TAC[SOURCE_BASIS_NEW_RECURSOR];
    UNDISCH_TAC `source_builtinRecursors S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_RECURSORS] THEN
    DISCH_THEN(MP_TAC o SPECL[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NAT_INTERPRETATION_BASIS;SOURCE_EQ_INTERPRETATION_BASIS;
     SOURCE_QUOT_INTERPRETATION_BASIS;SOURCE_BASIS_OLD_LOOKUP;distinctness "option"]]);;
let source_basis_recursors_theorems = [
 "SOURCE_FIND_CONST_NAME",SOURCE_FIND_CONST_NAME;
 "SOURCE_LOOKUP_NAME",SOURCE_LOOKUP_NAME;
 "SOURCE_BASIS_RECURSOR_TAG",SOURCE_BASIS_RECURSOR_TAG;
 "SOURCE_BASIS_OWN_EQ",SOURCE_BASIS_OWN_EQ;
 "SOURCE_BASIS_OWN_NAT",SOURCE_BASIS_OWN_NAT;
 "SOURCE_BASIS_OWN_QUOT",SOURCE_BASIS_OWN_QUOT;
 "SOURCE_BASIS_NEW_RECURSOR",SOURCE_BASIS_NEW_RECURSOR;
 "SOURCE_BUILTIN_RECURSORS_BASIS",SOURCE_BUILTIN_RECURSORS_BASIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BASIS RECURSORS VERIFIED] %s\n%!" name)source_basis_recursors_theorems;;
