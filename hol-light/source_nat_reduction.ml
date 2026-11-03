(* Source-framed Nat reductions use the actual stored RHS interpretation laws. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_parameters;;
open Source_constants;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Source_claims;;
open Source_io;;
open Nat_iota;;
open Source_iota;;
open Source_iota_nat;;
let SOURCE_FRAME_CONSTANT = prove
 (`!d c us. source_frame d (EConst c us)`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM]);;
let SOURCE_FRAME_MKAPPN = prove
 (`!args d f. source_frame d (mkAppN f args) <=> source_frame d f /\ ALL (source_frame d) args`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN; SOURCE_FRAME_APP; ALL] THEN MESON_TAC[]);;
let SOURCE_READ_MKAPPN = prove
 (`!args d f. source_readAt d (mkAppN f args) = mkAppN (source_readAt d f) (MAP (source_readAt d) args)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[mkAppN; MAP] THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN]);;
let SOURCE_NAT_RHS_CLOSED = prove
 (`source_closedWithParams [uParamName] nat_zeroRhs /\ source_closedWithParams [uParamName] nat_succRhs`,
  REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS; NAT_ZERO_RHS; NAT_SUCC_RHS; n_recMotive; n_recSucc; n_natT;
    SOURCE_EXPR_PARAMS; SOURCE_LEVEL_PARAMS; SOURCE_FVARRANGE; SOURCE_BVARBOUND; ALL; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NAT_RHS_INSTANTIATED = prove
 (`!u. source_fvarRange (source_instantiateLevels [uParamName] [u] nat_zeroRhs) = 0 /\
    source_bvarBound (source_instantiateLevels [uParamName] [u] nat_zeroRhs) = 0 /\
    source_fvarRange (source_instantiateLevels [uParamName] [u] nat_succRhs) = 0 /\
    source_bvarBound (source_instantiateLevels [uParamName] [u] nat_succRhs) = 0 /\
    source_instantiateLevels [uParamName] [u] nat_zeroRhs = instL [uParamName] [u] nat_zeroRhs /\
    source_instantiateLevels [uParamName] [u] nat_succRhs = instL [uParamName] [u] nat_succRhs`,
  GEN_TAC THEN STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CLOSED_WITH_PARAMS] SOURCE_NAT_RHS_CLOSED) THEN
  ASM_SIMP_TAC[SOURCE_INSTANTIATE_LEVELS_LEGACY; LENGTH; SOURCE_INSTL_RANGE; SOURCE_INSTL_BOUND]);;
let SOURCE_NAT_ZERO_RED = prove
 (`!S cval env phi d u m z s. SetTheory S /\ NatInterpretation S env cval ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []])
      (mkAppN (source_instantiateLevels [uParamName] [u] nat_zeroRhs) [m;z;s])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d m /\ source_frame d z /\ source_frame d s` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN; ALL]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPEC `u:klevel` SOURCE_NAT_RHS_INSTANTIATED) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels [uParamName] [u] nat_zeroRhs = instL [uParamName] [u] nat_zeroRhs`) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels [uParamName] [u] nat_succRhs = instL [uParamName] [u] nat_succRhs`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN; ALL] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; mkAppN; SOURCE_FVARLEAVES; SOURCE_ZERO_RANGE_LEAVES; APPEND; MEM_APPEND; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `Gamma:kexpr list`; `u:klevel`;
    `source_readAt d m`; `source_readAt d z`; `source_readAt d s`] NAT_ZERO_GRED_SOUND) THEN
  ASM_REWRITE_TAC[GRedSem] THEN DISCH_THEN(MP_TAC o ISPECL [`phi:kname->num`; `rho:num->V`]) THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []])) phi rho` THEN
  UNDISCH_TAC `~(interp S cval env (source_readAt d (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []])) phi rho = st_pt S)` THEN
  ASM_SIMP_TAC[SOURCE_READ_MKAPPN; MAP; SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_CLOSE_NO_FVARS] THEN MESON_TAC[]);;
let SOURCE_NAT_SUCC_RED = prove
 (`!S cval env phi d u m z s n. SetTheory S /\ NatInterpretation S env cval ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n])
      (mkAppN (source_instantiateLevels [uParamName] [u] nat_succRhs) [m;z;s;n])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d m /\ source_frame d z /\ source_frame d s /\ source_frame d n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN; SOURCE_FRAME_APP; ALL]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPEC `u:klevel` SOURCE_NAT_RHS_INSTANTIATED) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels [uParamName] [u] nat_zeroRhs = instL [uParamName] [u] nat_zeroRhs`) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels [uParamName] [u] nat_succRhs = instL [uParamName] [u] nat_succRhs`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN; ALL] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; mkAppN; SOURCE_FVARLEAVES; SOURCE_ZERO_RANGE_LEAVES; APPEND; MEM_APPEND; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `Gamma:kexpr list`; `u:klevel`;
    `source_readAt d m`; `source_readAt d z`; `source_readAt d s`; `source_readAt d n`] NAT_SUCC_GRED_SOUND) THEN
  ASM_REWRITE_TAC[GRedSem] THEN DISCH_THEN(MP_TAC o ISPECL [`phi:kname->num`; `rho:num->V`]) THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n])) phi rho` THEN
  UNDISCH_TAC `~(interp S cval env (source_readAt d (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n])) phi rho = st_pt S)` THEN
  ASM_SIMP_TAC[SOURCE_READ_MKAPPN; MAP; SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_CLOSE_NO_FVARS] THEN MESON_TAC[]);;
let SOURCE_NAT_ZERO_EXECUTION_SOUND = prove
 (`!S cval env phi d u m z s r e'. SetTheory S /\
    source_iotaRec SourceVerified r source_identityPrepare (n_installedEnv env) d
      (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []]) = INR (SOME e') ==>
    source_redClaim S (n_recVal S cval) (n_installedEnv env) phi d
      (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []]) e'`,
  REWRITE_TAC[SOURCE_NAT_ZERO_FIRES; injectivity "sum"; injectivity "option"] THEN
  MESON_TAC[SOURCE_NAT_ZERO_RED; NAT_INSTALLED_INTERPRETATION]);;
let SOURCE_NAT_SUCC_EXECUTION_SOUND = prove
 (`!S cval env phi d u m z s n r e'. SetTheory S /\
    source_iotaRec SourceVerified r source_identityPrepare (n_installedEnv env) d
      (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n]) = INR (SOME e') ==>
    source_redClaim S (n_recVal S cval) (n_installedEnv env) phi d
      (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n]) e'`,
  REWRITE_TAC[SOURCE_NAT_SUCC_FIRES; injectivity "sum"; injectivity "option"] THEN
  MESON_TAC[SOURCE_NAT_SUCC_RED; NAT_INSTALLED_INTERPRETATION]);;
let source_nat_reduction_theorems = [
 "SOURCE_FRAME_CONSTANT",SOURCE_FRAME_CONSTANT;
 "SOURCE_FRAME_MKAPPN",SOURCE_FRAME_MKAPPN;
 "SOURCE_READ_MKAPPN",SOURCE_READ_MKAPPN;
 "SOURCE_NAT_RHS_CLOSED",SOURCE_NAT_RHS_CLOSED;
 "SOURCE_NAT_RHS_INSTANTIATED",SOURCE_NAT_RHS_INSTANTIATED;
 "SOURCE_NAT_ZERO_RED",SOURCE_NAT_ZERO_RED;
 "SOURCE_NAT_SUCC_RED",SOURCE_NAT_SUCC_RED;
 "SOURCE_NAT_ZERO_EXECUTION_SOUND",SOURCE_NAT_ZERO_EXECUTION_SOUND;
 "SOURCE_NAT_SUCC_EXECUTION_SOUND",SOURCE_NAT_SUCC_EXECUTION_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT REDUCTION VERIFIED] %s\n%!" name) source_nat_reduction_theorems;;
