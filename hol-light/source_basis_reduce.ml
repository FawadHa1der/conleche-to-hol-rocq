(* Retained compiler-reduction identities survive graded basis installation. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Source_trust_pins;;
open Source_reduce_certificate;;
open Source_reduce_retained;;
open Source_axiom_model;;
open Source_basis_native;;
let SOURCE_REDUCE_READINGS_GRADED = prove
 (`!S cval env c phi rho. GradedEnvModel S env cval /\ source_reduceStoredOk env c ==>
   GradedDenoted S cval env(EConst c [])phi rho /\ GradedDenoted S cval env(source_reduceElemTy c)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_STORED_EXACT] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GradedDenoted] THEN EXISTS_TAC `CIAxiom(source_reduceOpCvA c)` THEN
    ASM_REWRITE_TAC[toConstantVal;SOURCE_REDUCE_OP_PARAMETERS;LENGTH];
    SUBGOAL_THEN `GradedDenoted S cval env(cv_type(source_reduceOpCvA c))phi rho` MP_TAC THENL
     [ASM_MESON_TAC[GradedEnvModel;toConstantVal];
      REWRITE_TAC[SOURCE_REDUCE_PINNED_TYPE;el 6(CONJUNCTS GradedDenoted)] THEN MESON_TAC[]]]);;
let SOURCE_REDUCE_IDENTITY_TRANSFER = prove
 (`!S cval env cval' out c. GradedEnvModel S env cval /\ GradedTransfer S cval env cval' out /\
   source_reduceStoredOk env c /\ source_reduceIdentity S cval env c ==> source_reduceIdentity S cval' out c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_REDUCE_IDENTITY_RETAINED] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `interp S cval' out(EConst c [])phi rho=interp S cval env(EConst c [])phi rho /\
    interp S cval' out(source_reduceElemTy c)phi rho=interp S cval env(source_reduceElemTy c)phi rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_REDUCE_READINGS_GRADED;GradedTransfer];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_REDUCE_IDENTITY_RETAINED]]);;
let SOURCE_REDUCE_INVARIANT_TRANSFER = prove
 (`!S cval env cval' out. GradedEnvModel S env cval /\ GradedTransfer S cval env cval' out /\ source_reduceInvariant S cval env /\
   (!c. MEM c source_reduceOpNames /\ source_reduceStoredOk out c ==> source_reduceStoredOk env c) ==>
   source_reduceInvariant S cval' out`,
  REWRITE_TAC[SOURCE_REDUCE_INVARIANT] THEN MESON_TAC[SOURCE_REDUCE_IDENTITY_TRANSFER]);;
let SOURCE_BASIS_REDUCE_LOOKUPS = prove
 (`!kind env c. MEM c source_reduceOpNames ==>
   Env_find(source_basisInstalled(source_basisDeclarations kind)env)c=Env_find env c`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REDUCE_OP_NAMES;MEM] THEN DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;SOURCE_BASIS_INSTALLED;n_add;ENV_FIND;env_consts;find_const;SOURCE_BASIS_NAMES;
    SOURCE_REDUCE_NAT_NAME;SOURCE_REDUCE_BOOL_NAME;SOURCE_LEAN_NAME;
    eqName;eqReflName;eqRecName;natName;natZeroName;natSuccName;natRecName;emptyName;emptyRecName;falseName;falseRecName;
    quotName;quotMkName;quotLiftName;quotIndName;quotSoundName;injectivity "kname";distinctness "kname";CONS_11;ARITH_EQ]);;
let SOURCE_BASIS_PRESERVES_REDUCE = prove
 (`!kind S env cval out. GradedEnvModel S env cval /\ source_reduceInvariant S cval env /\ source_checkBasis env kind=INR out ==>
   source_reduceInvariant S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_REDUCE_INVARIANT_TRANSFER THEN
  MAP_EVERY EXISTS_TAC [`cval:kname->(kname->num)->V`;`env:kenv`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_BASIS_TRANSFER];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`env:kenv`;`kind:basis_kind`;`out:kenv`] SOURCE_CHECK_BASIS_RUN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_reduceStoredOk out c` THEN ASM_SIMP_TAC[SOURCE_REDUCE_STORED_EXACT;SOURCE_BASIS_REDUCE_LOOKUPS]);;
let source_basis_reduce_theorems = [
 "SOURCE_REDUCE_READINGS_GRADED",SOURCE_REDUCE_READINGS_GRADED;
 "SOURCE_REDUCE_IDENTITY_TRANSFER",SOURCE_REDUCE_IDENTITY_TRANSFER;
 "SOURCE_REDUCE_INVARIANT_TRANSFER",SOURCE_REDUCE_INVARIANT_TRANSFER;
 "SOURCE_BASIS_REDUCE_LOOKUPS",SOURCE_BASIS_REDUCE_LOOKUPS;
 "SOURCE_BASIS_PRESERVES_REDUCE",SOURCE_BASIS_PRESERVES_REDUCE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE BASIS REDUCE VERIFIED] %s\n%!" name) source_basis_reduce_theorems;;
