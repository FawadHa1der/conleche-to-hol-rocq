(* Framed source beta/zeta and function-position reduction. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_frame;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Source_claims;;
open Source_io;;
open Source_io_app;;
open Source_io_let;;
let SOURCE_RED_BETA = prove
 (`!S cval env phi d A body a. SetTheory S ==>
    source_redClaim S cval env phi d (EApp (ELam A body) a) (source_inst1 a 0 body)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body /\ source_frame d a`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_APP; SOURCE_FRAME_LAM]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM_APPEND] THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`body:kexpr`; `a:kexpr`; `0`; `l:num#kexpr`] SOURCE_INSTANTIATE_LEAVES) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 a 0 body) = inst0 (source_closeN d 1 body) (source_readAt d a)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; inst0] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
      (ISPECL [`body:kexpr`; `a:kexpr`; `d:num`; `0`] SOURCE_CLOSE_INSTANTIATE)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
    `source_readAt d A`; `source_closeN d 1 body`; `source_readAt d a`] GRED_BETA_SOUND) THEN
  ASM_REWRITE_TAC[GRedSem] THEN DISCH_THEN(MP_TAC o ISPECL [`phi:kname->num`; `rho:num->V`]) THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EApp (ELam A body) a)) phi rho` THEN
  UNDISCH_TAC `~(interp S cval env (source_readAt d (EApp (ELam A body) a)) phi rho = st_pt S)` THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE] THEN MESON_TAC[]);;
let SOURCE_RED_ZETA = prove
 (`!S cval env phi d A v body.
    source_redClaim S cval env phi d (ELet A v body) (source_inst1 v 0 body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d v /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_LET_PARTS]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_IO_LET_LEAVES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 v 0 body) = inst0 (source_closeN d 1 body) (source_readAt d v)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; inst0] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
      (ISPECL [`body:kexpr`; `v:kexpr`; `d:num`; `0`] SOURCE_CLOSE_INSTANTIATE)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`phi:kname->num`; `rho:num->V`] (REWRITE_RULE[GRedSem]
    (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
      `source_readAt d A`; `source_readAt d v`; `source_closeN d 1 body`] GRED_ZETA_SOUND))) THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (ELet A v body)) phi rho` THEN
  UNDISCH_TAC `~(interp S cval env (source_readAt d (ELet A v body)) phi rho = st_pt S)` THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE] THEN MESON_TAC[]);;
let SOURCE_RED_APPFN = prove
 (`!S cval env phi d f f' a. source_redClaim S cval env phi d f f' ==>
    source_redClaim S cval env phi d (EApp f a) (EApp f' a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d f /\ source_frame d a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d f' /\ source_leavesSub f' f` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[SOURCE_FRAME_APP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `source_leavesSub f' f` THEN REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma f /\ source_leavesGr S cval env phi d f rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_APP; SOURCE_LEAVES_GR_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(interp S cval env (source_readAt d f) phi rho = st_pt S)` ASSUME_TAC THENL
   [MATCH_MP_TAC GFN_NE_PT THEN EXISTS_TAC `source_readAt d a` THEN
    UNDISCH_TAC `~(interp S cval env (source_readAt d (EApp f a)) phi rho = st_pt S)` THEN REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted]
    (ASSUME `GradedDenoted S cval env (source_readAt d (EApp f a)) phi rho`))) THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d f') phi rho /\
    interp S cval env (source_readAt d f) phi rho = interp S cval env (source_readAt d f') phi rho` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_redClaim S cval env phi d f f'` THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`p:bool`; `A:V`; `B:V->V`] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[]]);;

let source_reduction_theorems = [
  "SOURCE_RED_BETA",SOURCE_RED_BETA;
  "SOURCE_RED_ZETA",SOURCE_RED_ZETA;
  "SOURCE_RED_APPFN",SOURCE_RED_APPFN;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE REDUCTION VERIFIED] %s\n%!" name) source_reduction_theorems;;
