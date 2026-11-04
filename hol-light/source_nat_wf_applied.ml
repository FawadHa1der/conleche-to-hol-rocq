(* Frames and exact annotation/context links of the certificate application.
   Both supported hypothesis list lengths are the source executable cases. *)
open Con_leche;;
open Source_syntax;;
open Source_io;;
open Source_constants;;
open Source_nat_context;;
open Source_nat_wf_statements;;
open Source_nat_wf_context;;
let SOURCE_WF_ALLOWED_APP = prove
 (`!h1 h2 f a. source_wfAllowed h1 h2 f /\ source_wfAllowed h1 h2 a ==> source_wfAllowed h1 h2(EApp f a)`,
  REWRITE_TAC[SOURCE_WF_ALLOWED; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_WF_ALLOWED_FVAR = prove
 (`!h1 h2 i ty. ((i<2 /\ ty=EConst natName []) \/ (i=2 /\ ty=h1) \/ (i=3 /\ ty=h2)) /\ source_natLeaves ty ==>
   source_wfAllowed h1 h2(EFVar i ty)`,
  REWRITE_TAC[SOURCE_WF_ALLOWED; SOURCE_FVARLEAVES; SOURCE_NAT_LEAVES; MEM; PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_WF_APPLIED_BASE = prove
 (`!proof h1 h2. source_fvarRange proof=0 /\ source_bvarBound proof=0 ==>
   source_frame 4(EApp(EApp proof(EFVar 0(EConst natName [])))(EFVar 1(EConst natName []))) /\
   source_wfAllowed h1 h2(EApp(EApp proof(EFVar 0(EConst natName [])))(EFVar 1(EConst natName [])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_APP] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CLOSED_FRAME];
      MATCH_MP_TAC SOURCE_WF_FVAR_FRAME THEN CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN
       REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND];
      MATCH_MP_TAC SOURCE_WF_FVAR_FRAME THEN CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN
       REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND]];
    ASM_SIMP_TAC[SOURCE_WF_ALLOWED; SOURCE_FVARLEAVES; SOURCE_ZERO_RANGE_LEAVES; MEM_APPEND; MEM; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;
let SOURCE_WF_APPLIED_ONE_FRAME = prove
 (`!proof h1 h2. source_fvarRange proof=0 /\ source_bvarBound proof=0 /\ source_frame 2 h1 /\ source_natLeaves h1 ==>
   source_frame 4(source_divModCertApplied proof[h1]) /\ source_wfAllowed h1 h2(source_divModCertApplied proof[h1])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`proof:kexpr`;`h1:kexpr`;`h2:kexpr`] SOURCE_WF_APPLIED_BASE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 4(EFVar 2 h1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_FVAR_FRAME THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `source_wfAllowed h1 h2(EFVar 2 h1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_ALLOWED_FVAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_WF_APPLIED_ONE] THEN ASM_MESON_TAC[SOURCE_FRAME_APP; SOURCE_WF_ALLOWED_APP]);;
let SOURCE_WF_APPLIED_TWO_FRAME = prove
 (`!proof h1 h2. source_fvarRange proof=0 /\ source_bvarBound proof=0 /\
   source_frame 2 h1 /\ source_natLeaves h1 /\ source_frame 2 h2 /\ source_natLeaves h2 ==>
   source_frame 4(source_divModCertApplied proof[h1;h2]) /\ source_wfAllowed h1 h2(source_divModCertApplied proof[h1;h2])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`proof:kexpr`;`h1:kexpr`;`h2:kexpr`] SOURCE_WF_APPLIED_ONE_FRAME) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 3 h2` ASSUME_TAC THENL
   [REWRITE_TAC[num_CONV `3`] THEN ASM_SIMP_TAC[SOURCE_FRAME_WEAKEN]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 4(EFVar 3 h2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_FVAR_FRAME THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `source_wfAllowed h1 h2(EFVar 3 h2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_ALLOWED_FVAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_WF_APPLIED_TWO; GSYM SOURCE_WF_APPLIED_ONE] THEN ASM_MESON_TAC[SOURCE_FRAME_APP; SOURCE_WF_ALLOWED_APP]);;
let source_nat_wf_applied_theorems = [
 "SOURCE_WF_ALLOWED_APP",SOURCE_WF_ALLOWED_APP;
 "SOURCE_WF_ALLOWED_FVAR",SOURCE_WF_ALLOWED_FVAR;
 "SOURCE_WF_APPLIED_BASE",SOURCE_WF_APPLIED_BASE;
 "SOURCE_WF_APPLIED_ONE_FRAME",SOURCE_WF_APPLIED_ONE_FRAME;
 "SOURCE_WF_APPLIED_TWO_FRAME",SOURCE_WF_APPLIED_TWO_FRAME];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF APPLIED VERIFIED] %s\n%!" name) source_nat_wf_applied_theorems;;
