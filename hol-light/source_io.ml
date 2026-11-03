(* Infer-only claims for the source checker's actual opening convention. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_frame;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Io_grade;;
open Source_claims;;
let SOURCE_PRE_ZERO = prove
 (`!n. PRE n = 0 <=> n <= 1`,
  REWRITE_TAC[GSYM(CONJUNCT1 LE); SOURCE_PRE_LE; ONE]);;
let SOURCE_FRAME_LAM = prove
 (`!d A body. source_frame d (ELam A body) <=>
    source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; LEVEL_MAX_ZERO;
    SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM_APPEND; SOURCE_PRE_ZERO] THEN MESON_TAC[]);;
let SOURCE_FRAME_APP = prove
 (`!d f a. source_frame d (EApp f a) <=> source_frame d f /\ source_frame d a`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; LEVEL_MAX_ZERO;
    SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_LEAVES_GR_LAM = prove
 (`!S cval env phi d A body rho. source_leavesGr S cval env phi d (ELam A body) rho <=>
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d body rho`,
  REWRITE_TAC[SOURCE_LEAVESGR; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_INFERRED_PI_LEAVES = prove
 (`!d A body ty. source_wscoped (SUC d) ty /\ source_leavesSub ty (source_inst1 (EFVar d A) 0 body) ==>
    source_leavesSub (EForall A (source_abstract1 d 0 ty)) (ELam A body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LEAVES_SUB; FORALL_PAIR_THM; SOURCE_FVARLEAVES; MEM_APPEND] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    SUBGOAL_THEN `MEM (p1,p2) (source_fvarLeaves ty) /\ ~(p1 = d)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_ABSTRACT_LEAVES THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`body:kexpr`; `EFVar d A`; `0`; `(p1:num,p2:kexpr)`] SOURCE_INSTANTIATE_LEAVES) THEN
      ASM_SIMP_TAC[SOURCE_FVARLEAVES; MEM; PAIR_EQ] THEN ASM_MESON_TAC[]]]);;
let SOURCE_IO_AT = prove
 (`!S cval env phi d e ty Gamma rho. source_ioClaim S cval env phi d e ty /\ source_frame d e /\
    source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d e rho /\ GradedDenoted S cval env (source_readAt d e) phi rho ==>
    source_openIORelN S cval env phi d e ty rho (interp S cval env (source_readAt d e) phi rho)`,
  REWRITE_TAC[SOURCE_IO_CLAIM] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE IO] SOURCE_IO_LAMBDA\n%!";;
let SOURCE_IO_LAMBDA = prove
 (`!S cval env phi d A body ty. SetTheory S /\
    source_ioClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) ty ==>
    source_ioClaim S cval env phi d (ELam A body) (EForall A (source_abstract1 d 0 ty))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IO_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_LAM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) ty /\ source_leavesSub ty (source_inst1 (EFVar d A) 0 body)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INFERRED_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_INFERRED_PI_LEAVES THEN ASM_MESON_TAC[SOURCE_FRAME]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_LAM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d body rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LEAVES_GR_LAM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A) 0 body) = source_closeN d 1 body` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`body:kexpr`; `d:num`; `A:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; ONE]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_NEUTRAL] THEN REWRITE_TAC[SOURCE_OPEN_IOREL] THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE] THEN
  SUBGOAL_THEN `source_closeN d 1 (source_abstract1 d 0 ty) = source_closeN (SUC d) 0 ty` SUBST1_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`ty:kexpr`; `d:num`; `0`] SOURCE_CLOSE_ABSTRACT)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]; ALL_TAC] THEN
  MATCH_MP_TAC GIO_LAM_REL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (ELam A body)) phi rho` THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE]; ALL_TAC] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho (source_readAt d A) /\
    GradedDenoted S cval env (source_closeN d 1 body) phi (vpush x rho)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (ELam A body)) phi rho` THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; SOURCE_GRADEDTY; GSYM ONE] THEN STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `GSat S cval env (CONS (source_readAt d A) Gamma) phi (vpush x rho)` ASSUME_TAC THENL
   [REWRITE_TAC[GSAT_CONS] THEN ASM_MESON_TAC[SOURCE_GRADEDTY; SOURCE_READ_AT]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) (vpush x rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORelN S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) ty (vpush x rho)
    (interp S cval env (source_readAt (SUC d) (source_inst1 (EFVar d A) 0 body)) phi (vpush x rho))` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_AT THEN EXISTS_TAC `CONS (source_readAt d A) Gamma` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_OPEN_IOREL; SOURCE_READ_AT; ONE] THEN MESON_TAC[]]);;

let source_io_theorems = [
  "SOURCE_PRE_ZERO",SOURCE_PRE_ZERO;
  "SOURCE_FRAME_LAM",SOURCE_FRAME_LAM;
  "SOURCE_FRAME_APP",SOURCE_FRAME_APP;
  "SOURCE_LEAVES_GR_LAM",SOURCE_LEAVES_GR_LAM;
  "SOURCE_INFERRED_PI_LEAVES",SOURCE_INFERRED_PI_LEAVES;
  "SOURCE_IO_AT",SOURCE_IO_AT;
  "SOURCE_IO_LAMBDA",SOURCE_IO_LAMBDA;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE IO VERIFIED] %s\n%!" name) source_io_theorems;;
