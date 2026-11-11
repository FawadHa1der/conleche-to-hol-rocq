(* Before Nat is installed, its reserved zero name is absent. Once the basis
   is installed, exact literal support persists. This covers arbitrary accepted
   declaration order without adding a check to the source program. *)
open Con_leche;;
open Source_declaration_checks;;
open Source_nat_growth;;
open Source_basis_heads;;
open Source_basis_recursors;;
open Source_axiom_stage;;
let SOURCE_NAT_GUARDED = new_definition
 `source_natGuarded env <=> Env_find env natZeroName=NONE \/ source_natLitSupported env`;;
let SOURCE_NAT_GUARDED_EMPTY = prove
 (`source_natGuarded Env_empty`,
  REWRITE_TAC[SOURCE_NAT_GUARDED;ENV_FIND;ENV_EMPTY;env_consts;find_const]);;
let SOURCE_NAT_GUARDED_READY = prove
 (`!env. source_natGuarded env ==> natLit_wf env ==> source_natLitSupported env`,
  REWRITE_TAC[SOURCE_NAT_GUARDED;natLit_wf] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_CHECKED_ZERO_OTHER = prove
 (`!r env cv ci. source_checkConstantVal r env cv=INR T /\ ci_name ci=cv_name cv ==> ~(ci_name ci=natZeroName)`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_RESERVED_BASIS_NAMES;MEM] THEN MESON_TAC[]);;
let SOURCE_NAT_GUARDED_CONS = prove
 (`!r env cv ci. source_natGuarded env /\ source_checkConstantVal r env cv=INR T /\ ci_name ci=cv_name cv ==>
   source_natGuarded(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ci_name ci=natZeroName)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_ZERO_OTHER];ALL_TAC] THEN
  UNDISCH_TAC `source_natGuarded env` THEN REWRITE_TAC[SOURCE_NAT_GUARDED] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN ASM_REWRITE_TAC[GSYM ENV_FIND];
    DISJ2_TAC THEN MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]]);;
let SOURCE_BASIS_NONNAT_ZERO = prove
 (`!kind env. ~(kind=BasisNat) ==> Env_find(source_basisInstalled(source_basisDeclarations kind)env)natZeroName=Env_find env natZeroName`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_BASIS_FOLD_LOOKUP_OTHER THEN
  UNDISCH_TAC `~(kind=BasisNat)` THEN SPEC_TAC(`kind:basis_kind`,`kind:basis_kind`) THEN
  MATCH_MP_TAC basis_kind_INDUCT THEN REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;SOURCE_BASIS_NAMES;
   eqName;eqReflName;eqRecName;emptyName;emptyRecName;falseName;falseRecName;quotName;quotMkName;quotLiftName;quotIndName;quotSoundName;natZeroName;
   distinctness "kname";injectivity "kname";distinctness "list";injectivity "list";ARITH_EQ]);;
let SOURCE_BASIS_NAT_SUPPORTED = prove
 (`!env out. source_checkBasis env BasisNat=INR out ==> source_natLitSupported out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`out:kenv`]SOURCE_BASIS_OWN_NAT) THEN
  ASM_REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NAT_SUPPORTED;SOURCE_OPT_GUARD;n_natRaw;n_zeroRaw;n_succRaw;
   SOURCE_NAT_IND_INFO;SOURCE_NAT_ZERO_INFO;SOURCE_NAT_SUCC_INFO;SOURCE_MONO_TYPE;cv_lparams;cv_type;n_natT]);;
let SOURCE_NAT_GUARDED_BASIS = prove
 (`!kind env out. source_natGuarded env /\ source_checkBasis env kind=INR out ==> source_natGuarded out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `kind=BasisNat` THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARDED;SOURCE_BASIS_NAT_SUPPORTED];
    UNDISCH_TAC `source_natGuarded env` THEN REWRITE_TAC[SOURCE_NAT_GUARDED] THEN DISCH_THEN DISJ_CASES_TAC THENL
     [ASM_MESON_TAC[SOURCE_BASIS_NONNAT_ZERO;SOURCE_CHECK_BASIS_RUN];
      DISJ2_TAC THEN MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_LOOKUP_GROWTH]]]);;
let SOURCE_NAT_GUARDED_AXIOM = prove
 (`!r env cv out. source_natGuarded env /\ source_checkAxiomStage r env cv=INR out ==> source_natGuarded out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_QUOTIENT_SOUND_RUN];
    SUBGOAL_THEN `source_natGuarded(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NAT_GUARDED_CONS THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
    MP_TAC(SPECL[`env:kenv`;`cv:constant_val`;`out:kenv`]SOURCE_CHECK_AXIOM_AFTER_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[]]);;
let source_nat_availability_theorems = [
 "SOURCE_NAT_GUARDED_EMPTY",SOURCE_NAT_GUARDED_EMPTY;
 "SOURCE_NAT_GUARDED_READY",SOURCE_NAT_GUARDED_READY;
 "SOURCE_CHECKED_ZERO_OTHER",SOURCE_CHECKED_ZERO_OTHER;
 "SOURCE_NAT_GUARDED_CONS",SOURCE_NAT_GUARDED_CONS;
 "SOURCE_BASIS_NONNAT_ZERO",SOURCE_BASIS_NONNAT_ZERO;
 "SOURCE_BASIS_NAT_SUPPORTED",SOURCE_BASIS_NAT_SUPPORTED;
 "SOURCE_NAT_GUARDED_BASIS",SOURCE_NAT_GUARDED_BASIS;
 "SOURCE_NAT_GUARDED_AXIOM",SOURCE_NAT_GUARDED_AXIOM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NAT AVAILABILITY VERIFIED] %s\n%!" name)source_nat_availability_theorems;;
