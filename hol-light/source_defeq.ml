(* Source equality on framed, annotated open expressions. *)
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
open Source_full;;
let SOURCE_DEFEQ_AT = prove
 (`!S cval env phi d a b Gamma rho. source_defeqClaim S cval env phi d a b /\
    source_frame d a /\ source_frame d b /\ source_ctxOkS S cval env phi d Gamma a /\ source_ctxOkS S cval env phi d Gamma b /\
    GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d a rho /\ source_leavesGr S cval env phi d b rho /\
    GradedDenoted S cval env (source_readAt d a) phi rho /\ GradedDenoted S cval env (source_readAt d b) phi rho /\
    ~(interp S cval env (source_readAt d a) phi rho = st_pt S) /\ ~(interp S cval env (source_readAt d b) phi rho = st_pt S) ==>
    interp S cval env (source_readAt d a) phi rho = interp S cval env (source_readAt d b) phi rho`,
  REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN MESON_TAC[]);;
let SOURCE_DEFEQ_REDL = prove
 (`!S cval env phi d a a' b. source_redClaim S cval env phi d a a' /\ source_defeqClaim S cval env phi d a' b ==>
    source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d a' /\ source_leavesSub a' a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `a:kexpr`; `a':kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_RED_AT) [] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma a' /\ source_leavesGr S cval env phi d a' rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `a':kexpr`; `b:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_DEFEQ_AT) THEN ASM_MESON_TAC[]);;
let SOURCE_DEFEQ_REDR = prove
 (`!S cval env phi d a b b'. source_redClaim S cval env phi d b b' /\ source_defeqClaim S cval env phi d a b' ==>
    source_defeqClaim S cval env phi d a b`,
  MESON_TAC[SOURCE_DEFEQ_REDL; SOURCE_DEFEQ_SYM]);;
let SOURCE_DEFEQ_SORT = prove
 (`!S cval env phi d u v. uc_equiv u v = SOME T ==> source_defeqClaim S cval env phi d (ESort u) (ESort v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM; SOURCE_READ_AT; SOURCE_CLOSEN; interp] THEN
  ASM_MESON_TAC[UC_EQUIV_SOUND]);;
let SOURCE_DEFEQ_CONSTANT = prove
 (`!S cval env phi d c us vs. uc_equivList us vs = SOME T ==> source_defeqClaim S cval env phi d (EConst c us) (EConst c vs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM; SOURCE_READ_AT; SOURCE_CLOSEN; interp] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC UC_EQUIVLIST_SUBSTFN THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEFEQ_FVAR = prove
 (`!S cval env phi d i A B. source_defeqClaim S cval env phi d (EFVar i A) (EFVar i B)`,
  REWRITE_TAC[SOURCE_DEFEQ_CLAIM; SOURCE_READ_AT; SOURCE_CLOSEN; interp]);;
let () = Printf.printf "[SOURCE DEFEQ] SOURCE_DEFEQ_APPLICATION\n%!";;
let SOURCE_DEFEQ_APPLICATION = prove
 (`!S cval env phi d f1 a1 f2 a2. SetTheory S /\ source_defeqClaim S cval env phi d f1 f2 /\
    source_defeqClaim S cval env phi d a1 a2 ==> source_defeqClaim S cval env phi d (EApp f1 a1) (EApp f2 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d f1 /\ source_frame d a1 /\ source_frame d f2 /\ source_frame d a2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma f1 /\ source_ctxOkS S cval env phi d Gamma a1 /\
    source_ctxOkS S cval env phi d Gamma f2 /\ source_ctxOkS S cval env phi d Gamma a2 /\
    source_leavesGr S cval env phi d f1 rho /\ source_leavesGr S cval env phi d a1 rho /\
    source_leavesGr S cval env phi d f2 rho /\ source_leavesGr S cval env phi d a2 rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_APP; SOURCE_LEAVES_GR_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env (EApp (source_readAt d f1) (source_readAt d a1)) phi rho /\
    GradedDenoted S cval env (EApp (source_readAt d f2) (source_readAt d a2)) phi rho /\
    ~(interp S cval env (EApp (source_readAt d f1) (source_readAt d a1)) phi rho = st_pt S) /\
    ~(interp S cval env (EApp (source_readAt d f2) (source_readAt d a2)) phi rho = st_pt S)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EApp f1 a1)) phi rho` THEN
    UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EApp f2 a2)) phi rho` THEN
    UNDISCH_TAC `~(interp S cval env (source_readAt d (EApp f1 a1)) phi rho = st_pt S)` THEN
    UNDISCH_TAC `~(interp S cval env (source_readAt d (EApp f2 a2)) phi rho = st_pt S)` THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `source_readAt d f1`; `source_readAt d a1`] GAPP_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A1:V` (X_CHOOSE_THEN `B1:V->V` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `source_readAt d f2`; `source_readAt d a2`] GAPP_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A2:V` (X_CHOOSE_THEN `B2:V->V` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d f1) phi rho /\ GradedDenoted S cval env (source_readAt d a1) phi rho /\
    GradedDenoted S cval env (source_readAt d f2) phi rho /\ GradedDenoted S cval env (source_readAt d a2) phi rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedDenoted]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d f1) phi rho = interp S cval env (source_readAt d f2) phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[GFN_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `A1:V = A2` ASSUME_TAC THENL
   [MATCH_MP_TAC SPINE_PISET_DOMAIN THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `B1:V->V`; `B2:V->V`; `interp S cval env (source_readAt d f1) phi rho`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d a1) phi rho = interp S cval env (source_readAt d a2) phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `A1:V`] THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[SOURCE DEFEQ] SOURCE_DEFEQ_PI\n%!";;
let SOURCE_DEFEQ_PI = prove
 (`!S cval env phi d A1 B1 A2 B2. source_defeqClaim S cval env phi d A1 A2 /\
    source_defeqClaim S cval env phi (SUC d) (source_inst1 (EFVar d A2) 0 B1) (source_inst1 (EFVar d A2) 0 B2) ==>
    source_defeqClaim S cval env phi d (EForall A1 B1) (EForall A2 B2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A1 /\ source_wscoped d B1 /\ source_bvarBound B1 <= 1 /\ source_leavesBounded B1 /\
    source_frame d A2 /\ source_wscoped d B2 /\ source_bvarBound B2 <= 1 /\ source_leavesBounded B2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A1 /\ source_ctxOkS S cval env phi d Gamma B1 /\
    source_ctxOkS S cval env phi d Gamma A2 /\ source_ctxOkS S cval env phi d Gamma B2 /\
    source_leavesGr S cval env phi d A1 rho /\ source_leavesGr S cval env phi d B1 rho /\
    source_leavesGr S cval env phi d A2 rho /\ source_leavesGr S cval env phi d B2 rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_PI; SOURCE_LEAVES_GR_PI]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (EForall A1 B1)) phi rho`))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (EForall A2 B2)) phi rho`))) THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d A1) phi rho = interp S cval env (source_readAt d A2) phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A2) 0 B1) = source_closeN d 1 B1 /\
    source_readAt (SUC d) (source_inst1 (EFVar d A2) 0 B2) = source_closeN d 1 B2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[SOURCE_READ_AT] THENL
     [MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`B1:kexpr`; `d:num`; `A2:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER));
      MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`B2:kexpr`; `d:num`; `A2:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER))] THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A2) 0 B1) /\ source_frame (SUC d) (source_inst1 (EFVar d A2) 0 B2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A2) Gamma) (source_inst1 (EFVar d A2) 0 B1) /\
    source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A2) Gamma) (source_inst1 (EFVar d A2) 0 B2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `GSat S cval env (CONS (source_readAt d A2) Gamma) phi (vpush x rho)` ASSUME_TAC THENL
   [REWRITE_TAC[GSAT_CONS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A2) 0 B1) (vpush x rho) /\
    source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A2) 0 B2) (vpush x rho)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `SUC d`;
    `source_inst1 (EFVar d A2) 0 B1`; `source_inst1 (EFVar d A2) 0 B2`; `CONS (source_readAt d A2) Gamma`; `vpush x (rho:num->V)`] SOURCE_DEFEQ_AT) THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]);;

let source_defeq_theorems = [
  "SOURCE_DEFEQ_AT",SOURCE_DEFEQ_AT;
  "SOURCE_DEFEQ_REDL",SOURCE_DEFEQ_REDL;
  "SOURCE_DEFEQ_REDR",SOURCE_DEFEQ_REDR;
  "SOURCE_DEFEQ_SORT",SOURCE_DEFEQ_SORT;
  "SOURCE_DEFEQ_CONSTANT",SOURCE_DEFEQ_CONSTANT;
  "SOURCE_DEFEQ_FVAR",SOURCE_DEFEQ_FVAR;
  "SOURCE_DEFEQ_APPLICATION",SOURCE_DEFEQ_APPLICATION;
  "SOURCE_DEFEQ_PI",SOURCE_DEFEQ_PI;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE DEFEQ VERIFIED] %s\n%!" name) source_defeq_theorems;;
