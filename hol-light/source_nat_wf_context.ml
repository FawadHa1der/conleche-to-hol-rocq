(* The exact four-variable context of WF certificate applications. *)
open Con_leche;;
open Source_syntax;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Source_binder;;
open Source_nat_context;;
let SOURCE_WF_CONTEXT = new_definition
 `source_wfContext h1 h2=[source_readAt 3 h2;source_readAt 2 h1;EConst natName [];EConst natName []]`;;
let SOURCE_WF_ALLOWED = new_definition
 `source_wfAllowed h1 h2 e <=> !i ty. MEM(i,ty)(source_fvarLeaves e) ==>
   (i<2 /\ ty=EConst natName []) \/ (i=2 /\ ty=h1) \/ (i=3 /\ ty=h2)`;;
let SOURCE_WF_ALLOWED_NAT = prove
 (`!h1 h2 e. source_natLeaves e ==> source_wfAllowed h1 h2 e`,
  REWRITE_TAC[SOURCE_NAT_LEAVES; SOURCE_WF_ALLOWED] THEN MESON_TAC[]);;
let SOURCE_WF_FRAME_MONO = prove
 (`!d d' e. d<=d' /\ source_frame d e ==> source_frame d' e`,
  REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_MONO]);;
let SOURCE_WF_FVAR_FRAME = prove
 (`!d i ty. i<d /\ source_frame i ty ==> source_frame d(EFVar i ty)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]);;
let SOURCE_WF_CONTEXT_OK = prove
 (`!S cval env phi h1 h2 e. source_frame 4 e /\ source_wfAllowed h1 h2 e ==>
   source_ctxOkS S cval env phi 4(source_wfContext h1 h2)e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CTX_FROM_LOOKUP THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_WF_CONTEXT; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_MESON_TAC[SOURCE_FRAME]; ASM_MESON_TAC[SOURCE_FRAME]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(i<2 /\ ty=EConst natName []) \/ (i=2 /\ ty=h1) \/ (i=3 /\ ty=h2)` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_ALLOWED]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [SUBGOAL_THEN `i=0 \/ i=1` MP_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_LEAF_INDEX]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[SOURCE_WF_CONTEXT; ctx_lookup; SOURCE_READ_AT; SOURCE_CLOSEN] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[SOURCE_WF_CONTEXT; ctx_lookup] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[SOURCE_WF_CONTEXT; ctx_lookup] THEN CONV_TAC NUM_REDUCE_CONV]);;
let SOURCE_WF_CONTEXT_LEAVES = prove
 (`!S cval env phi rho h1 h2 e. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env natName(ESort(LSucc LZero)) /\ source_wfAllowed h1 h2 e /\
   source_gradedTy S cval env phi rho(source_readAt 4 h1) /\ source_gradedTy S cval env phi rho(source_readAt 4 h2) ==>
   source_leavesGr S cval env phi 4 e rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_ALLOWED; SOURCE_LEAVESGR] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ty=EConst natName [] \/ ty=h1 \/ ty=h2` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN
  ASM_MESON_TAC[SOURCE_NAT_CONTEXT_GRADE]);;
let SOURCE_WF_TYPE_WEAKEN = prove
 (`!S cval env phi d e rho x. source_frame d e /\ source_gradedTy S cval env phi rho(source_readAt d e) ==>
   source_gradedTy S cval env phi (vpush x rho)(source_readAt(SUC d)e)`,
  SIMP_TAC[SOURCE_GRADEDTY; SOURCE_GRADED_WEAKEN; SOURCE_INTERP_WEAKEN]);;
let SOURCE_WF_CONTEXT_SAT = prove
 (`!S cval env phi h1 h2 rho v1 v2. source_frame 2 h2 /\ GSat S cval env source_natEquationContext phi rho /\
   source_gradedTy S cval env phi rho(source_readAt 2 h1) /\ source_gradedTy S cval env phi rho(source_readAt 2 h2) /\
   st_mem S v1(interp S cval env(source_readAt 2 h1)phi rho) /\ st_mem S v2(interp S cval env(source_readAt 2 h2)phi rho) ==>
   GSat S cval env(source_wfContext h1 h2)phi(vpush v2(vpush v1 rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_WF_CONTEXT; GSYM SOURCE_NAT_EQUATION_CONTEXT; GSAT_CONS] THEN
  ASM_SIMP_TAC[num_CONV `3`; SOURCE_GRADED_WEAKEN; SOURCE_INTERP_WEAKEN] THEN ASM_MESON_TAC[SOURCE_GRADEDTY]);;
let SOURCE_WF_CONTEXT_GRADES = prove
 (`!S cval env phi h1 h2 rho v1 v2. source_frame 2 h1 /\ source_frame 2 h2 /\
   source_gradedTy S cval env phi rho(source_readAt 2 h1) /\ source_gradedTy S cval env phi rho(source_readAt 2 h2) ==>
   source_gradedTy S cval env phi(vpush v2(vpush v1 rho))(source_readAt 4 h1) /\
   source_gradedTy S cval env phi(vpush v2(vpush v1 rho))(source_readAt 4 h2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 3 h1 /\ source_frame 3 h2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[num_CONV `3`] THEN ASM_SIMP_TAC[SOURCE_FRAME_WEAKEN]; ALL_TAC] THEN
  REWRITE_TAC[num_CONV `4`] THEN CONJ_TAC THEN MATCH_MP_TAC SOURCE_WF_TYPE_WEAKEN THEN ASM_REWRITE_TAC[num_CONV `3`] THEN
  MATCH_MP_TAC SOURCE_WF_TYPE_WEAKEN THEN ASM_REWRITE_TAC[]);;
let source_nat_wf_context_theorems = [
 "SOURCE_WF_ALLOWED_NAT",SOURCE_WF_ALLOWED_NAT;
 "SOURCE_WF_FRAME_MONO",SOURCE_WF_FRAME_MONO;
 "SOURCE_WF_FVAR_FRAME",SOURCE_WF_FVAR_FRAME;
 "SOURCE_WF_CONTEXT_OK",SOURCE_WF_CONTEXT_OK;
 "SOURCE_WF_CONTEXT_LEAVES",SOURCE_WF_CONTEXT_LEAVES;
 "SOURCE_WF_TYPE_WEAKEN",SOURCE_WF_TYPE_WEAKEN;
 "SOURCE_WF_CONTEXT_SAT",SOURCE_WF_CONTEXT_SAT;
 "SOURCE_WF_CONTEXT_GRADES",SOURCE_WF_CONTEXT_GRADES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF CONTEXT VERIFIED] %s\n%!" name) source_nat_wf_context_theorems;;
