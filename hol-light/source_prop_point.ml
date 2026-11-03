(* Proof-point elimination preserves the hereditary infer-only case. *)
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
open Source_io_pi;;
let SOURCE_PROP_POINT = new_definition
 `source_propPoint S cval env phi d ty <=> source_frame d ty ==> !Gamma rho value.
    source_ctxOkS S cval env phi d Gamma ty /\ GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d ty rho /\
    source_openIORel S cval env phi d ty rho value ==> value = st_pt S`;;
let SOURCE_PROP_MEMBER_POINT = prove
 (`!S cval env phi d ty tt u Gamma rho value. SetTheory S /\
    source_ioClaim S cval env phi d ty tt /\ source_redClaim S cval env phi d tt (ESort u) /\
    (!A B. tt = EForall A B ==> ESort u = tt) /\ Level_eval phi u = 0 /\ source_frame d ty /\
    source_ctxOkS S cval env phi d Gamma ty /\ GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d ty rho /\
    GIOMem S cval env phi (source_readAt d ty) rho value ==> value = st_pt S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GIOMem] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (source_readAt d ty) phi rho) (st_typeU S (Level_eval phi u))` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_TYPE_IN_SORT THEN MAP_EVERY EXISTS_TAC [`tt:kexpr`; `Gamma:kexpr list`] THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY];
    ASM_SIMP_TAC[st_typeU; ST_MEM_UNIV_ZERO] THEN ASM_MESON_TAC[]]);;
let SOURCE_PROP_NON_PI = prove
 (`!S cval env phi d ty tt u. SetTheory S /\ (!A B. ~(ty = EForall A B)) /\
    source_ioClaim S cval env phi d ty tt /\ source_redClaim S cval env phi d tt (ESort u) /\
    (!A B. tt = EForall A B ==> ESort u = tt) /\ Level_eval phi u = 0 ==> source_propPoint S cval env phi d ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROP_POINT] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_OPEN_IOREL; GIORel] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_PROP_MEMBER_POINT THEN MAP_EVERY EXISTS_TAC [`cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
      `d:num`; `ty:kexpr`; `tt:kexpr`; `u:klevel`; `Gamma:kexpr list`; `rho:num->V`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[GIO_HERED_SHAPE; SOURCE_READ_PI_SHAPE]]);;
let () = Printf.printf "[SOURCE PROP POINT] SOURCE_PROP_PI\n%!";;
let SOURCE_PROP_PI = prove
 (`!S cval env phi d A B tt u. SetTheory S /\
    source_ioClaim S cval env phi d (EForall A B) tt /\ source_redClaim S cval env phi d tt (ESort u) /\
    (!X Y. tt = EForall X Y ==> ESort u = tt) /\ Level_eval phi u = 0 /\
    source_propPoint S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 B) ==>
    source_propPoint S cval env phi d (EForall A B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROP_POINT] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_OPEN_IOREL; GIORel] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_PROP_MEMBER_POINT THEN MAP_EVERY EXISTS_TAC [`cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
      `d:num`; `EForall A B`; `tt:kexpr`; `u:klevel`; `Gamma:kexpr list`; `rho:num->V`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d B /\ source_bvarBound B <= 1 /\ source_leavesBounded B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma B /\
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d B rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_PI; SOURCE_LEAVES_GR_PI]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A) 0 B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (source_inst1 (EFVar d A) 0 B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A) 0 B) = source_closeN d 1 B` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`B:kexpr`; `d:num`; `A:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; ONE]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GIO_HERED_FORALL; GSYM ONE]
    (ASSUME `GIOHered S cval env phi (source_readAt d (EForall A B)) rho value`))) THEN
  SUBGOAL_THEN `GSat S cval env (CONS (source_readAt d A) Gamma) phi (vpush x rho)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSAT_CONS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 B) (vpush x rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY]; ALL_TAC] THEN
  SUBGOAL_THEN `st_app S value x = st_pt S` MP_TAC THENL
   [UNDISCH_TAC `source_propPoint S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 B)` THEN
    REWRITE_TAC[SOURCE_PROP_POINT] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`CONS (source_readAt d A) Gamma`; `vpush x (rho:num->V)`; `st_app S value x`]) THEN
    ASM_REWRITE_TAC[SOURCE_OPEN_IOREL] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_PROP_PROOF_IRRELEVANCE = prove
 (`!S cval env phi d a ta b. source_ioClaim S cval env phi d a ta /\ source_propPoint S cval env phi d ta ==>
    source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d ta /\ source_leavesSub ta a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma ta /\ source_leavesGr S cval env phi d ta rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORelN S cval env phi d a ta rho (interp S cval env (source_readAt d a) phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d a) phi rho = st_pt S` MP_TAC THENL
   [UNDISCH_TAC `source_propPoint S cval env phi d ta` THEN REWRITE_TAC[SOURCE_PROP_POINT] THEN ASM_MESON_TAC[SOURCE_OPEN_IORELN];
    ASM_REWRITE_TAC[]]);;

let source_prop_point_theorems = [
 "SOURCE_PROP_MEMBER_POINT",SOURCE_PROP_MEMBER_POINT;
 "SOURCE_PROP_NON_PI",SOURCE_PROP_NON_PI;
 "SOURCE_PROP_PI",SOURCE_PROP_PI;
 "SOURCE_PROP_PROOF_IRRELEVANCE",SOURCE_PROP_PROOF_IRRELEVANCE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROP POINT VERIFIED] %s\n%!" name) source_prop_point_theorems;;
