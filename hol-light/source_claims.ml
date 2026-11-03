(* Source callback claims carry frames and leaf provenance alongside semantics.
   Operational mutual soundness must establish these claims for successful runs. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Io_grade;;
let SOURCE_OPEN_IOREL = new_definition
 `source_openIORel S cval env phi d ty rho v <=> GIORel S cval env phi (source_readAt d ty) rho v`;;
let SOURCE_OPEN_IORELN = new_definition
 `source_openIORelN S cval env phi d e ty rho v <=> source_openIORel S cval env phi d ty rho v /\
    (source_neutral e ==> v = st_pt S \/ GIOMem S cval env phi (source_readAt d ty) rho v)`;;
let SOURCE_FULL_CLAIM = new_definition
 `source_fullClaim S cval env phi d e ty <=> source_frame d e ==> source_frame d ty /\ source_leavesSub ty e /\
    !Gamma rho. source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\
      source_leavesGr S cval env phi d e rho ==>
      GradedDenoted S cval env (source_readAt d e) phi rho /\
      source_gradedTy S cval env phi rho (source_readAt d ty) /\
      st_mem S (interp S cval env (source_readAt d e) phi rho) (interp S cval env (source_readAt d ty) phi rho)`;;
let SOURCE_IO_CLAIM = new_definition
 `source_ioClaim S cval env phi d e ty <=> source_frame d e ==> source_frame d ty /\ source_leavesSub ty e /\
    !Gamma rho. source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\
      source_leavesGr S cval env phi d e rho /\ GradedDenoted S cval env (source_readAt d e) phi rho ==>
      source_openIORelN S cval env phi d e ty rho (interp S cval env (source_readAt d e) phi rho)`;;
let SOURCE_RED_CLAIM = new_definition
 `source_redClaim S cval env phi d e e' <=> source_frame d e ==> source_frame d e' /\ source_leavesSub e' e /\
    !Gamma rho. source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\
      source_leavesGr S cval env phi d e rho /\ GradedDenoted S cval env (source_readAt d e) phi rho /\
      ~(interp S cval env (source_readAt d e) phi rho = st_pt S) ==>
      GradedDenoted S cval env (source_readAt d e') phi rho /\
      interp S cval env (source_readAt d e) phi rho = interp S cval env (source_readAt d e') phi rho`;;
let SOURCE_DEFEQ_CLAIM = new_definition
 `source_defeqClaim S cval env phi d a b <=>
    !Gamma rho. source_frame d a /\ source_frame d b /\
      source_ctxOkS S cval env phi d Gamma a /\ source_ctxOkS S cval env phi d Gamma b /\ GSat S cval env Gamma phi rho /\
      source_leavesGr S cval env phi d a rho /\ source_leavesGr S cval env phi d b rho /\
      GradedDenoted S cval env (source_readAt d a) phi rho /\ GradedDenoted S cval env (source_readAt d b) phi rho /\
      ~(interp S cval env (source_readAt d a) phi rho = st_pt S) /\ ~(interp S cval env (source_readAt d b) phi rho = st_pt S) ==>
      interp S cval env (source_readAt d a) phi rho = interp S cval env (source_readAt d b) phi rho`;;
let SOURCE_IO_NEUTRAL_MEMBER = prove
 (`!S cval env phi d e ty rho v. source_openIORelN S cval env phi d e ty rho v /\ source_neutral e /\ ~(v = st_pt S) ==>
    GIOMem S cval env phi (source_readAt d ty) rho v`,
  REWRITE_TAC[SOURCE_OPEN_IORELN] THEN MESON_TAC[]);;
let SOURCE_IO_POINT = prove
 (`!S cval env phi d e ty rho. source_openIORelN S cval env phi d e ty rho (st_pt S)`,
  REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_OPEN_IOREL; GIORel]);;
let SOURCE_IO_OF_MEMBER = prove
 (`!S cval env phi d e ty rho v. GIOMem S cval env phi (source_readAt d ty) rho v ==>
    source_openIORelN S cval env phi d e ty rho v`,
  REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_OPEN_IOREL; GIORel] THEN MESON_TAC[]);;
let SOURCE_FULL_IO = prove
 (`!S cval env phi d e ty. source_fullClaim S cval env phi d e ty ==> source_ioClaim S cval env phi d e ty`,
  REWRITE_TAC[SOURCE_FULL_CLAIM; SOURCE_IO_CLAIM; SOURCE_OPEN_IORELN; SOURCE_OPEN_IOREL; GIORel; GIOMem; SOURCE_GRADEDTY] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE CLAIMS] SOURCE_FULL_FVAR\n%!";;
let SOURCE_FULL_FVAR = prove
 (`!S cval env phi d i ty. source_fullClaim S cval env phi d (EFVar i ty) ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FULL_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d ty /\ source_leavesSub ty (EFVar i ty)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_FVAR_TYPE]; ASM_REWRITE_TAC[]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `Gamma:kexpr list`; `EFVar i ty`; `i:num`; `ty:kexpr`; `rho:num->V`] SOURCE_LEAF_MEMBER) THEN
  ASM_REWRITE_TAC[SOURCE_FVARLEAVES; MEM; SOURCE_READ_AT; SOURCE_CLOSEN; ADD_CLAUSES; GradedDenoted; interp]);;
let () = Printf.printf "[SOURCE CLAIMS] SOURCE_FULL_SORT\n%!";;
let SOURCE_FULL_SORT = prove
 (`!S cval env phi d u. SetTheory S ==> source_fullClaim S cval env phi d (ESort u) (ESort (LSucc u))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_FULL_CLAIM; SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; SOURCE_LEAVES_BOUNDED;
    SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM; SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_GRADEDTY; GradedDenoted; interp; LEVEL_EVAL] THEN
  ASM_SIMP_TAC[ST_ISTY_TYPEU; ST_TYPEU_MEM_TYPEU_SUCC]);;
let SOURCE_RED_REFL = prove
 (`!S cval env phi d e. source_redClaim S cval env phi d e e`,
  REWRITE_TAC[SOURCE_RED_CLAIM; SOURCE_LEAVES_SUB_REFL] THEN SIMP_TAC[]);;
let () = Printf.printf "[SOURCE CLAIMS] SOURCE_RED_TRANS\n%!";;
let SOURCE_RED_TRANS = prove
 (`!S cval env phi d e e' e''. source_redClaim S cval env phi d e e' /\ source_redClaim S cval env phi d e' e'' ==>
    source_redClaim S cval env phi d e e''`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d e' /\ source_leavesSub e' e` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d e'' /\ source_leavesSub e'' e'` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_LEAVES_SUB_TRANS]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d e') phi rho /\
    interp S cval env (source_readAt d e) phi rho = interp S cval env (source_readAt d e') phi rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma e' /\ source_leavesGr S cval env phi d e' rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ASM_MESON_TAC[]]);;
let SOURCE_DEFEQ_REFL = prove
 (`!S cval env phi d e. source_defeqClaim S cval env phi d e e`,
  REWRITE_TAC[SOURCE_DEFEQ_CLAIM]);;
let SOURCE_DEFEQ_SYM = prove
 (`!S cval env phi d a b. source_defeqClaim S cval env phi d a b ==> source_defeqClaim S cval env phi d b a`,
  REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN MESON_TAC[]);;
let SOURCE_READ_PI_SHAPE = prove
 (`!d ty A B. source_readAt d ty = EForall A B ==> ?X Y. ty = EForall X Y`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_CLAIM_MEM_RED = prove
 (`!S cval env phi d ty ty' Gamma rho v.
    source_redClaim S cval env phi d ty ty' /\ source_frame d ty /\ source_ctxOkS S cval env phi d Gamma ty /\
    GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d ty rho /\
    GIOMem S cval env phi (source_readAt d ty) rho v ==>
    GIOMem S cval env phi (source_readAt d ty') rho v`,
  REWRITE_TAC[SOURCE_RED_CLAIM; GIOMem] THEN MESON_TAC[ST_ISTY_NE_PT]);;
let SOURCE_CLAIM_REL_RED = prove
 (`!S cval env phi d ty ty' Gamma rho v.
    source_redClaim S cval env phi d ty ty' /\ source_frame d ty /\ (!A B. ty = EForall A B ==> ty' = ty) /\
    source_ctxOkS S cval env phi d Gamma ty /\ GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d ty rho /\
    source_openIORel S cval env phi d ty rho v ==> source_openIORel S cval env phi d ty' rho v`,
  REWRITE_TAC[SOURCE_OPEN_IOREL; GIORel] THEN
  MESON_TAC[SOURCE_CLAIM_MEM_RED; GIO_HERED_SHAPE; SOURCE_READ_PI_SHAPE]);;
let SOURCE_CLAIM_RELN_RED = prove
 (`!S cval env phi d e ty ty' Gamma rho v.
    source_redClaim S cval env phi d ty ty' /\ source_frame d ty /\ (!A B. ty = EForall A B ==> ty' = ty) /\
    source_ctxOkS S cval env phi d Gamma ty /\ GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d ty rho /\
    source_openIORelN S cval env phi d e ty rho v ==> source_openIORelN S cval env phi d e ty' rho v`,
  REWRITE_TAC[SOURCE_OPEN_IORELN] THEN MESON_TAC[SOURCE_CLAIM_MEM_RED; SOURCE_CLAIM_REL_RED]);;

let source_claims_theorems = [
  "SOURCE_IO_NEUTRAL_MEMBER",SOURCE_IO_NEUTRAL_MEMBER;
  "SOURCE_IO_POINT",SOURCE_IO_POINT;
  "SOURCE_IO_OF_MEMBER",SOURCE_IO_OF_MEMBER;
  "SOURCE_FULL_IO",SOURCE_FULL_IO;
  "SOURCE_FULL_FVAR",SOURCE_FULL_FVAR;
  "SOURCE_FULL_SORT",SOURCE_FULL_SORT;
  "SOURCE_RED_REFL",SOURCE_RED_REFL;
  "SOURCE_RED_TRANS",SOURCE_RED_TRANS;
  "SOURCE_DEFEQ_REFL",SOURCE_DEFEQ_REFL;
  "SOURCE_DEFEQ_SYM",SOURCE_DEFEQ_SYM;
  "SOURCE_READ_PI_SHAPE",SOURCE_READ_PI_SHAPE;
  "SOURCE_CLAIM_MEM_RED",SOURCE_CLAIM_MEM_RED;
  "SOURCE_CLAIM_REL_RED",SOURCE_CLAIM_REL_RED;
  "SOURCE_CLAIM_RELN_RED",SOURCE_CLAIM_RELN_RED;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE CLAIMS VERIFIED] %s\n%!" name) source_claims_theorems;;
