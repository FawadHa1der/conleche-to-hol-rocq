(* The infer-only Pi branch preserves its infer-only domain and body calls. *)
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
open Source_io;;
open Source_io_app;;
open Source_full;;
open Source_inference;;
let SOURCE_IO_TYPE_IN_SORT = prove
 (`!S cval env phi d e s u Gamma rho. SetTheory S /\ source_ioClaim S cval env phi d e s /\
    source_redClaim S cval env phi d s (ESort u) /\ (!A B. s = EForall A B ==> ESort u = s) /\
    source_frame d e /\ source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d e rho /\ source_gradedTy S cval env phi rho (source_readAt d e) ==>
    st_mem S (interp S cval env (source_readAt d e) phi rho) (st_typeU S (Level_eval phi u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d s /\ source_leavesSub s e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma s /\ source_leavesGr S cval env phi d s rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORelN S cval env phi d e s rho (interp S cval env (source_readAt d e) phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[SOURCE_GRADEDTY]; ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORelN S cval env phi d e (ESort u) rho (interp S cval env (source_readAt d e) phi rho)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_CLAIM_RELN_RED THEN MAP_EVERY EXISTS_TAC [`s:kexpr`; `Gamma:kexpr list`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d (ESort u) = ESort u` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_OPEN_IOREL; GIORel; GIOHered; GIOMem; interp] THEN
  ASM_MESON_TAC[ST_ISTY_NE_PT; SOURCE_GRADEDTY]);;
let () = Printf.printf "[SOURCE IO PI] SOURCE_IO_PI\n%!";;
let SOURCE_IO_PI = prove
 (`!S cval env phi d A body s t u v. SetTheory S /\ source_ioClaim S cval env phi d A s /\
    source_redClaim S cval env phi d s (ESort u) /\ (!X Y. s = EForall X Y ==> ESort u = s) /\
    source_ioClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) t /\
    source_redClaim S cval env phi (SUC d) t (ESort v) /\ (!X Y. t = EForall X Y ==> ESort v = t) ==>
    source_ioClaim S cval env phi d (EForall A body) (ESort (LIMax u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IO_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body /\
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d body rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_PI; SOURCE_LEAVES_GR_PI]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (EForall A body)) phi rho`))) THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho (source_readAt d A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GRADEDTY]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (source_readAt d A) phi rho) (st_typeU S (Level_eval phi u))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_TYPE_IN_SORT THEN MAP_EVERY EXISTS_TAC [`s:kexpr`; `Gamma:kexpr list`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A) 0 body) = source_closeN d 1 body` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`body:kexpr`; `d:num`; `A:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
    st_mem S (interp S cval env (source_closeN d 1 body) phi (vpush x rho)) (st_typeU S (Level_eval phi v))` ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `GSat S cval env (CONS (source_readAt d A) Gamma) phi (vpush x rho)` ASSUME_TAC THENL
     [REWRITE_TAC[GSAT_CONS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) (vpush x rho)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `SUC d`;
      `source_inst1 (EFVar d A) 0 body`; `t:kexpr`; `v:klevel`; `CONS (source_readAt d A) Gamma`; `vpush x (rho:num->V)`] SOURCE_IO_TYPE_IN_SORT) THEN
    ASM_SIMP_TAC[SOURCE_GRADEDTY] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_IO_OF_MEMBER THEN REWRITE_TAC[GIOMem; SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; interp; GSYM ONE; LEVEL_EVAL] THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_SIMP_TAC[ST_ISTY_TYPEU] THEN MATCH_MP_TAC ST_PIV_MEM_TYPEU THEN ASM_SIMP_TAC[]);;
let SOURCE_IO_PI_BODY = prove
 (`!S cval r env phi d A body s t u v. SetTheory S /\
    source_call_infer r env d A = INR s /\ source_ensureSort r env d s = INR u /\
    source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 body) = INR t /\ source_ensureSort r env (SUC d) t = INR v /\
    source_ioClaim S cval env phi d A s /\ source_redClaim S cval env phi d s (ESort u) /\
    (!X Y. s = EForall X Y ==> ESort u = s) /\
    source_ioClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) t /\ source_redClaim S cval env phi (SUC d) t (ESort v) /\
    (!X Y. t = EForall X Y ==> ESort v = t) ==>
    source_inferOnlyBody r env d (EForall A body) = INR (ESort (LIMax u v)) /\
    source_ioClaim S cval env phi d (EForall A body) (ESort (LIMax u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY; SOURCE_BIND_INR] THEN
  MATCH_MP_TAC SOURCE_IO_PI THEN MAP_EVERY EXISTS_TAC [`s:kexpr`; `t:kexpr`] THEN ASM_REWRITE_TAC[]);;

let source_io_pi_theorems = [
  "SOURCE_IO_TYPE_IN_SORT",SOURCE_IO_TYPE_IN_SORT;
  "SOURCE_IO_PI",SOURCE_IO_PI;
  "SOURCE_IO_PI_BODY",SOURCE_IO_PI_BODY;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE IO PI VERIFIED] %s\n%!" name) source_io_pi_theorems;;
