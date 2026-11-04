(* Basis installation preserves existing arithmetic certificates while
   installing only the exact sixteen primitive declarations. *)
open Con_leche;;
open Recursor_transfer;;
open Source_basis_stage;;
open Source_basis_model;;
open Source_nat_growth;;
open Source_nat_invariant;;
open Source_nat_retained;;
open Source_nat_wf_invariant;;
let SOURCE_LOOKUP_GROWTH_TRANS = prove
 (`!env mid out. source_lookupGrowth env mid /\ source_lookupGrowth mid out ==> source_lookupGrowth env out`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN MESON_TAC[]);;
let SOURCE_BASIS_LOOKUP_GROWTH = prove
 (`!ds env. source_basisFresh ds env ==> source_lookupGrowth env(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_BASIS_FRESH;SOURCE_BASIS_INSTALLED] THENL
   [REWRITE_TAC[SOURCE_LOOKUP_GROWTH];REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `n_add h env` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[n_add] THEN MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BASIS_NONDEF = prove
 (`!kind. ALL(\ci. const_value ci=NONE)(source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;
    eqCI;e_reflRaw;e_recRaw;n_natRaw;n_zeroRaw;n_succRaw;n_recRaw;emptyCI;falseCI;
    z_emptyRec;z_falseRec;z_recRaw;q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw;const_value]);;
let SOURCE_BASIS_STORED_REFLECT = prove
 (`!ds env c. ALL(\ci. const_value ci=NONE)ds /\ source_natOpStored(source_basisInstalled ds env)c ==> source_natOpStored env c`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_BASIS_INSTALLED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_natOpStored(n_add h env)c` ASSUME_TAC THENL [ASM_MESON_TAC[];
    ASM_MESON_TAC[SOURCE_NAT_STORED_NONDEF_REFLECT;n_add]]);;
let SOURCE_ZERO_TRANSFER = prove
 (`!S cval env ci carrier recursor. Env_find env(ci_name ci)=NONE /\ Env_find(n_add ci env)recursor=NONE ==>
   GradedTransfer S cval env
    (extend_cval recursor(\psi. st_pt S)(extend_cval(ci_name ci)(\psi. st_empty S)cval))
    (n_add(z_recRaw carrier recursor)(n_add ci env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
  MAP_EVERY EXISTS_TAC [`extend_cval(ci_name ci)(\psi. st_empty S)cval`;`n_add ci env`] THEN CONJ_TAC THENL
   [REWRITE_TAC[n_add] THEN MATCH_MP_TAC GRADED_TRANSFER_FRESH THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`S:st_ops`;`extend_cval(ci_name ci)(\psi. st_empty S)cval`;`n_add ci env`;
      `z_recRaw carrier recursor`;`\psi:kname->num. st_pt S`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;z_recRaw;toConstantVal;cv_name;GSYM n_add]]);;
let SOURCE_BASIS_TRANSFER = prove
 (`!kind S env cval out. source_checkBasis env kind=INR out ==>
   GradedTransfer S cval env(source_basisReading kind S cval)out`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_INSTALLED_EXACT;SOURCE_BASIS_DECLARATIONS;
    SOURCE_BASIS_FRESH;SOURCE_BASIS_NAMES;SOURCE_BASIS_READING] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_EQ_TRANSFER THEN ASM_REWRITE_TAC[e_eqEnv;e_reflEnv];
    MATCH_MP_TAC SOURCE_NAT_TRANSFER THEN ASM_REWRITE_TAC[n_natEnv;n_zeroEnv;n_succEnv];
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`emptyCI`;`emptyName`;`emptyRecName`] SOURCE_ZERO_TRANSFER) THEN
    ASM_REWRITE_TAC[SOURCE_BASIS_NAMES;z_emptyVal;z_emptyInstalled;z_emptyEnv;z_emptyRec];
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`falseCI`;`falseName`;`falseRecName`] SOURCE_ZERO_TRANSFER) THEN
    ASM_REWRITE_TAC[SOURCE_BASIS_NAMES;z_falseVal;z_falseInstalled;z_falseEnv;z_falseRec];
    MATCH_MP_TAC SOURCE_QUOT_TRANSFER THEN ASM_REWRITE_TAC[q_formerEnv;q_mkEnv;q_liftEnv;q_indEnv]]);;
let SOURCE_BASIS_PRESERVES_NATIVE = prove
 (`!kind S env cval out. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkBasis env kind=INR out ==>
   source_natCertified S(source_basisReading kind S cval)out /\ source_wfCertified S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S cval env(source_basisReading kind S cval)out /\ source_lookupGrowth env out /\
   (!c. source_natOpStored out c ==> source_natOpStored env c)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_BASIS_TRANSFER];ALL_TAC] THEN
    MP_TAC(SPECL [`env:kenv`;`kind:basis_kind`;`out:kenv`] SOURCE_CHECK_BASIS_RUN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BASIS_LOOKUP_GROWTH;SOURCE_BASIS_STORED_REFLECT;SOURCE_BASIS_NONDEF];
    CONJ_TAC THENL [MATCH_MP_TAC SOURCE_NAT_CERTIFIED_CONSERVATIVE;MATCH_MP_TAC SOURCE_WF_CERTIFIED_CONSERVATIVE] THEN
    MAP_EVERY EXISTS_TAC [`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_basis_native_theorems = [
 "SOURCE_LOOKUP_GROWTH_TRANS",SOURCE_LOOKUP_GROWTH_TRANS;
 "SOURCE_BASIS_LOOKUP_GROWTH",SOURCE_BASIS_LOOKUP_GROWTH;
 "SOURCE_BASIS_NONDEF",SOURCE_BASIS_NONDEF;
 "SOURCE_BASIS_STORED_REFLECT",SOURCE_BASIS_STORED_REFLECT;
 "SOURCE_ZERO_TRANSFER",SOURCE_ZERO_TRANSFER;
 "SOURCE_BASIS_TRANSFER",SOURCE_BASIS_TRANSFER;
 "SOURCE_BASIS_PRESERVES_NATIVE",SOURCE_BASIS_PRESERVES_NATIVE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE BASIS NATIVE VERIFIED] %s\n%!" name) source_basis_native_theorems;;
