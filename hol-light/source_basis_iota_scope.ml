(* All pinned basis rules satisfy the same raw-scope predicates as accepted
   generated rules. No special exemption is used by structural reduction. *)
open Con_leche;;
open Source_basis_scope;;
open Source_block_iota_scopes;;
let SOURCE_IOTA_INFO_SCOPED = new_definition
 `source_iotaInfoScoped ci <=> match ci with CIRec cv mi rp rules -> rp<=mi+1 /\
   ALL(\rl. source_fvarRange(rr_rhs rl)=0 /\ source_bvarBound(rr_rhs rl)=0)rules /\
   ALL(\rl. !ls pins. rr_fire rl=FireNested ls pins ==> source_pinsScoped rp pins)rules | _ -> T`;;
let SOURCE_IOTA_SCOPE_CONS = prove
 (`!env ci. source_iotaScoped env /\ source_iotaInfoScoped ci ==>
   source_iotaScoped(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_SCOPED] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RULES_SCOPE_CONS;MATCH_MP_TAC SOURCE_RULE_RHS_CONS] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `source_iotaInfoScoped ci` THEN ASM_REWRITE_TAC[SOURCE_IOTA_INFO_SCOPED;GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_BASIS_IOTA_INFO_SCOPED = prove
 (`!kind. ALL source_iotaInfoScoped(source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;SOURCE_IOTA_INFO_SCOPED;
    eqCI; e_reflRaw; e_recRaw; e_recMotive; e_recMinor; e_ap2; e_ap3; e_eqConst; e_reflConst;
    n_natRaw; n_zeroRaw; n_succRaw; n_recRaw; n_natT; n_recMotive; n_recSucc;
    emptyCI; falseCI; z_emptyRec; z_falseRec; z_recRaw;
    q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw; q_rel; q_liftF; q_liftH; q_indMotive; q_indMinor;
    q_ap2; q_ap3; q_quotConst; q_mkConst; q_eqConst; MK_rec_rule;rr_fire;rr_rhs;distinctness "rec_fire";
    SOURCE_FVARRANGE;SOURCE_BVARBOUND;ALL] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_BASIS_INSTALLED_IOTA_SCOPE = prove
 (`!ds env. ALL source_iotaInfoScoped ds /\ source_iotaScoped env ==> source_iotaScoped(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_BASIS_INSTALLED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[n_add] THEN
  MATCH_MP_TAC SOURCE_IOTA_SCOPE_CONS THEN ASM_REWRITE_TAC[]);;
let SOURCE_BASIS_IOTA_SCOPE = prove
 (`!env kind out. source_iotaScoped env /\ source_checkBasis env kind=INR out ==> source_iotaScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BASIS_INSTALLED_IOTA_SCOPE THEN ASM_REWRITE_TAC[SOURCE_BASIS_IOTA_INFO_SCOPED]);;
let source_basis_iota_scope_theorems=[
 "SOURCE_IOTA_SCOPE_CONS",SOURCE_IOTA_SCOPE_CONS;
 "SOURCE_BASIS_IOTA_INFO_SCOPED",SOURCE_BASIS_IOTA_INFO_SCOPED;
 "SOURCE_BASIS_INSTALLED_IOTA_SCOPE",SOURCE_BASIS_INSTALLED_IOTA_SCOPE;
 "SOURCE_BASIS_IOTA_SCOPE",SOURCE_BASIS_IOTA_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BASIS IOTA SCOPE VERIFIED] %s\n%!" name)source_basis_iota_scope_theorems;;
