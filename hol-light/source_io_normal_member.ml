(* Infer-only membership at a non-Pi normal form uses actual Pi rigidity. *)
open Con_leche;;
open Io_grade;;
open Source_claims;;
open Source_io;;
open Source_context;;
open Source_syntax;;
let SOURCE_IO_NORMAL_MEMBER = prove
 (`!S cval env phi d e ty nf. source_ioClaim S cval env phi d e ty /\
   source_redClaim S cval env phi d ty nf /\ (!A B. ty=EForall A B ==> nf=ty) /\
   (!A B. ~(nf=EForall A B)) /\ source_frame d e ==>
   source_frame d nf /\ source_leavesSub nf e /\
   !Gamma rho. source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d e rho /\ GradedDenoted S cval env(source_readAt d e)phi rho /\
    ~(interp S cval env(source_readAt d e)phi rho=st_pt S) ==>
    GIOMem S cval env phi(source_readAt d nf)rho(interp S cval env(source_readAt d e)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d ty /\ source_leavesSub ty e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d nf /\ source_leavesSub nf e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM;SOURCE_LEAVES_SUB_TRANS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_openIORel S cval env phi d ty rho(interp S cval env(source_readAt d e)phi rho)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
     `e:kexpr`;`ty:kexpr`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_IO_AT) THEN
    ASM_REWRITE_TAC[SOURCE_OPEN_IORELN] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORel S cval env phi d nf rho(interp S cval env(source_readAt d e)phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLAIM_REL_RED THEN MAP_EVERY EXISTS_TAC[`ty:kexpr`;`Gamma:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CTX_SUB;SOURCE_LEAVES_GR_SUB];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_readAt d nf`;`rho:num->V`;`interp S cval env(source_readAt d e)phi rho`]GIO_REL_NON_PI) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_OPEN_IOREL] THEN ASM_MESON_TAC[SOURCE_READ_PI_SHAPE]);;
let source_io_normal_member_theorems = ["SOURCE_IO_NORMAL_MEMBER",SOURCE_IO_NORMAL_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE IO NORMAL MEMBER VERIFIED] %s\n%!" name)source_io_normal_member_theorems;;
