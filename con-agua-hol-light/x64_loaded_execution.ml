(* ========================================================================= *)
(* x64_loaded_execution.ml: Faithful HOL Light port of:                      *)
(*   1. `X64InterpOverlay.v`: complete 17-instruction operational simulation *)
(*      over the entire fixed-width x64 instruction language under code      *)
(*      overlay (`X64_OVERLAY_ADDR`, `X64_OVERLAY_SHIFT_COUNT`,              *)
(*      `X64_OVERLAY_READ_MEM`, `X64_OVERLAY_READ_RM`, `X64_OVERLAY_READ_OP`,*)
(*      `X64_OVERLAY_WRITE_MEM`, `X64_OVERLAY_WRITE_RM`,                     *)
(*      `X64_OVERLAY_UNDEF_PRODUCT`, and `X64_INTERP_OVERLAY`).              *)
(*   2. `X64LoadedExecution.v`: lifting static execution (`x64_ev`) to       *)
(*      repeated instruction fetch and byte decoding directly from live      *)
(*      physical memory (`x64_current_bytes`, `X64_CURRENT_BYTES_PREFIX`,    *)
(*      `x64_loaded_fetch`, `x64_encoded`, `x64_image_encoding`,             *)
(*      `X64_LOADED_FETCH_AGREES`, `x64_loaded_step`, `x64_loaded_ev`,       *)
(*      `X64_LOADED_STEP_MONO`, `X64_LOADED_EV_{BASE,INDUCT,STEP}`,          *)
(*      `X64_LOADED_STEP_SIMULATION`, `X64_LOADED_EXECUTION`, and            *)
(*      `X64_LOADED_FROM_HIDDEN`).                                           *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open Agua_checker_abi_result;;
open X64_code_overlay;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64InterpOverlay.v` — Full 17-Instruction Overlay Simulation     *)
(* ------------------------------------------------------------------------- *)
let X64_OVERLAY_ADDR = prove
 (`!image s t a. x64_data_overlay image s t ==> x64_eval_addr s a = x64_eval_addr t a`,
  REWRITE_TAC[x64_data_overlay] THEN REPEAT STRIP_TAC THEN
  SPEC_TAC (`a:x64_addr`, `a:x64_addr`) THEN MATCH_MP_TAC x64_addr_INDUCT THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[x64_eval_addr]);;

let X64_OVERLAY_SHIFT_COUNT = prove
 (`!image s t c. x64_data_overlay image s t ==> x64_shift_count s c = x64_shift_count t c`,
  REWRITE_TAC[x64_data_overlay] THEN REPEAT STRIP_TAC THEN
  SPEC_TAC (`c:x64_cnt`, `c:x64_cnt`) THEN MATCH_MP_TAC x64_cnt_INDUCT THEN
  ASM_REWRITE_TAC[x64_shift_count]);;

let X64_OVERLAY_READ_MEM = prove
 (`!image n s t a k l.
     x64_data_overlay image s t /\
     (!v. k v s ==> l v t) /\
     x64_read_mem_all n s a k ==>
     x64_read_mem_all n t a l`,
  REWRITE_TAC[x64_data_overlay; x64_read_mem_all] THEN REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
    (ISPEC `x64_load n (x64_dmem s) a` (cases "option")) THENL
   [UNDISCH_TAC `(match x64_load n (x64_dmem s) a with SOME v -> k (W64 v) s | NONE -> F)` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `x64_load n (x64_dmem t) a = SOME v` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_LOAD THEN
      MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `x64_dmem s`] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(match x64_load n (x64_dmem s) a with SOME v -> k (W64 v) s | NONE -> F)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]);;

let X64_OVERLAY_READ_RM = prove
 (`!image n s t rm k l.
     x64_data_overlay image s t /\
     (!v. k v s ==> l v t) /\
     x64_read_rm_all n s rm k ==>
     x64_read_rm_all n t rm l`,
  REPEAT GEN_TAC THEN SPEC_TAC (`rm:x64_rm`, `rm:x64_rm`) THEN
  MATCH_MP_TAC x64_rm_INDUCT THEN REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `x64_read_rm_all n s (XReg a) k` THEN
    REWRITE_TAC[x64_read_rm_all] THEN
    SUBGOAL_THEN `x64_regs s = x64_regs t` SUBST1_TAC THENL
     [UNDISCH_TAC `x64_data_overlay image s t` THEN REWRITE_TAC[x64_data_overlay] THEN
      STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    UNDISCH_TAC `x64_read_rm_all n s (XMem a) k` THEN
    REWRITE_TAC[x64_read_rm_all] THEN
    SUBGOAL_THEN `x64_eval_addr t a = x64_eval_addr s a` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC X64_OVERLAY_ADDR THEN
      EXISTS_TAC `image:word64->byte8 option` THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN MATCH_MP_TAC X64_OVERLAY_READ_MEM THEN
      MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `s:x64_data`; `k:word64->x64_data->bool`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_OVERLAY_READ_OP = prove
 (`!image s t src k l.
     x64_data_overlay image s t /\
     (!v. k v s ==> l v t) /\
     x64_read_op_all s src k ==>
     x64_read_op_all t src l`,
  REPEAT GEN_TAC THEN SPEC_TAC (`src:x64_opnd`, `src:x64_opnd`) THEN
  MATCH_MP_TAC x64_opnd_INDUCT THEN REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `x64_read_op_all s (XRM a) k` THEN REWRITE_TAC[x64_read_op_all] THEN
    DISCH_TAC THEN MATCH_MP_TAC X64_OVERLAY_READ_RM THEN
    MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `s:x64_data`; `k:word64->x64_data->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `x64_read_op_all s (XImm a) k` THEN REWRITE_TAC[x64_read_op_all] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_OVERLAY_WRITE_MEM = prove
 (`!image n s t a v k l.
     x64_data_overlay image s t /\
     (!x y. x64_data_overlay image x y /\ k x ==> l y) /\
     x64_write_mem_all n s a v k ==>
     x64_write_mem_all n t a v l`,
  REWRITE_TAC[x64_data_overlay; x64_write_mem_all] THEN REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `old:num` ASSUME_TAC)
    (ISPEC `x64_load n (x64_dmem s) a` (cases "option")) THENL
   [UNDISCH_TAC `(match x64_load n (x64_dmem s) a with SOME old -> k (x64_set_mem s (x64_store n (x64_dmem s) a (U64 v))) | NONE -> F)` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `x64_load n (x64_dmem t) a = SOME old` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_LOAD THEN
      MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `x64_dmem s`] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `x64_set_mem s (x64_store n (x64_dmem s) a (U64 v))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[x64_set_mem; x64_regs; x64_stat; x64_dmem] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC X64_OVERLAY_STORE THEN EXISTS_TAC `old:num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `(match x64_load n (x64_dmem s) a with SOME old -> k (x64_set_mem s (x64_store n (x64_dmem s) a (U64 v))) | NONE -> F)` THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]]);;

let X64_OVERLAY_WRITE_RM = prove
 (`!image n s t dst v k l.
     x64_data_overlay image s t /\
     (!x y. x64_data_overlay image x y /\ k x ==> l y) /\
     x64_write_rm_all n s dst v k ==>
     x64_write_rm_all n t dst v l`,
  REPEAT GEN_TAC THEN SPEC_TAC (`dst:x64_rm`, `dst:x64_rm`) THEN
  MATCH_MP_TAC x64_rm_INDUCT THEN REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `x64_write_rm_all n s (XReg a) v k` THEN REWRITE_TAC[x64_write_rm_all] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `x64_set_reg s a (W64 (U64 v MOD bytes_modulus n))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    UNDISCH_TAC `x64_write_rm_all n s (XMem a) v k` THEN REWRITE_TAC[x64_write_rm_all] THEN
    SUBGOAL_THEN `x64_eval_addr t a = x64_eval_addr s a` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC X64_OVERLAY_ADDR THEN
      EXISTS_TAC `image:word64->byte8 option` THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN MATCH_MP_TAC X64_OVERLAY_WRITE_MEM THEN
      MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `s:x64_data`; `k:x64_data->bool`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_OVERLAY_UNDEF_PRODUCT = prove
 (`!image s t ovf k l.
     x64_data_overlay image s t /\
     (!x y. x64_data_overlay image x y /\ k x ==> l y) /\
     x64_undef_product_all s ovf k ==>
     x64_undef_product_all t ovf l`,
  REWRITE_TAC[x64_undef_product_all] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `x64_set_flags s (MK_flags ovf pf af zf sf ovf)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC X64_OVERLAY_FLAGS THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_ACCEPT_TAC]);;

(* Reusable combinator tactics for the 17 instruction cases *)
let x64_ov_read_op_tac =
  MATCH_MP_TAC X64_OVERLAY_READ_OP THEN
  W (fun (asl, _) ->
    let ov_tm = find (fun (_, th) -> is_comb (concl th) && fst (strip_comb (concl th)) = `x64_data_overlay`) asl in
    let img = rand (rator (rator (concl (snd ov_tm)))) in
    let s_tm = rand (rator (concl (snd ov_tm))) in
    let h_tm = concl (snd (hd asl)) in
    let k_tm = rand h_tm in
    MAP_EVERY EXISTS_TAC [img; s_tm; k_tm]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC (REDEPTH_CONV BETA_CONV);
    FIRST_ASSUM ACCEPT_TAC];;

let x64_ov_read_rm_tac =
  MATCH_MP_TAC X64_OVERLAY_READ_RM THEN
  W (fun (asl, _) ->
    let ov_tm = find (fun (_, th) -> is_comb (concl th) && fst (strip_comb (concl th)) = `x64_data_overlay`) asl in
    let img = rand (rator (rator (concl (snd ov_tm)))) in
    let s_tm = rand (rator (concl (snd ov_tm))) in
    let h_tm = concl (snd (hd asl)) in
    let k_tm = rand h_tm in
    MAP_EVERY EXISTS_TAC [img; s_tm; k_tm]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC (REDEPTH_CONV BETA_CONV);
    FIRST_ASSUM ACCEPT_TAC];;

let x64_ov_read_mem_tac =
  MATCH_MP_TAC X64_OVERLAY_READ_MEM THEN
  W (fun (asl, _) ->
    let ov_tm = find (fun (_, th) -> is_comb (concl th) && fst (strip_comb (concl th)) = `x64_data_overlay`) asl in
    let img = rand (rator (rator (concl (snd ov_tm)))) in
    let s_tm = rand (rator (concl (snd ov_tm))) in
    let h_tm = concl (snd (hd asl)) in
    let k_tm = rand h_tm in
    MAP_EVERY EXISTS_TAC [img; s_tm; k_tm]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC (REDEPTH_CONV BETA_CONV);
    FIRST_ASSUM ACCEPT_TAC];;

let x64_ov_write_rm_tac ov_tac =
  MATCH_MP_TAC X64_OVERLAY_WRITE_RM THEN
  W (fun (asl, _) ->
    let ov_tm = find (fun (_, th) -> is_comb (concl th) && fst (strip_comb (concl th)) = `x64_data_overlay`) asl in
    let img = rand (rator (rator (concl (snd ov_tm)))) in
    let h_tm = concl (snd (hd asl)) in
    let s_tm = rand (rator (rator (rator h_tm))) in
    let k_tm = rand h_tm in
    MAP_EVERY EXISTS_TAC [img; s_tm; k_tm]) THEN
  REPEAT CONJ_TAC THENL
   [ov_tac;
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:x64_data` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let x64_ov_write_mem_tac ov_tac =
  MATCH_MP_TAC X64_OVERLAY_WRITE_MEM THEN
  W (fun (asl, _) ->
    let ov_tm = find (fun (_, th) -> is_comb (concl th) && fst (strip_comb (concl th)) = `x64_data_overlay`) asl in
    let img = rand (rator (rator (concl (snd ov_tm)))) in
    let h_tm = concl (snd (hd asl)) in
    let s_tm = rand (rator (rator (rator h_tm))) in
    let k_tm = rand h_tm in
    MAP_EVERY EXISTS_TAC [img; s_tm; k_tm]) THEN
  REPEAT CONJ_TAC THENL
   [ov_tac;
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:x64_data` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let X64_INTERP_OVERLAY = prove
 (`!ins image ls npc s t k l j h.
     x64_data_overlay image s t /\
     (!x y. x64_data_overlay image x y /\ k x ==> l y) /\
     (!p x y. x64_data_overlay image x y /\ j p x ==> h p y) /\
     x64_interp_all ls npc ins s k j ==>
     x64_interp_all ls npc ins t l h`,
  MATCH_MP_TAC x64_instr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_interp_all] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THENL
   [(* XMov64 *)
    x64_ov_read_op_tac THEN GEN_TAC THEN DISCH_TAC THEN
    x64_ov_write_rm_tac (FIRST_ASSUM ACCEPT_TAC);
    (* XMov32 *)
    x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
    x64_ov_write_rm_tac (FIRST_ASSUM ACCEPT_TAC);
    (* XMovZX8 *)
    SUBGOAL_THEN `x64_eval_addr t a1 = x64_eval_addr s a1` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC X64_OVERLAY_ADDR THEN
      EXISTS_TAC `image:word64->byte8 option` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    x64_ov_read_mem_tac THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `x64_set_reg s a0 v` THEN CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    (* XMov8 *)
    x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `x64_eval_addr t a0 = x64_eval_addr s a0` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC X64_OVERLAY_ADDR THEN
      EXISTS_TAC `image:word64->byte8 option` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    x64_ov_write_mem_tac (FIRST_ASSUM ACCEPT_TAC);
    (* XLea *)
    SUBGOAL_THEN `x64_eval_addr t a1 = x64_eval_addr s a1` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC X64_OVERLAY_ADDR THEN
      EXISTS_TAC `image:word64->byte8 option` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `x64_set_reg s a0 (x64_eval_addr s a1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    (* XBin *)
    POP_ASSUM MP_TAC THEN
    SPEC_TAC (`a0:x64_bin`, `bop:x64_bin`) THEN MATCH_MP_TAC x64_bin_INDUCT THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISCH_TAC THENL
     [(* XAdd *)
      x64_ov_read_op_tac THEN GEN_TAC THEN DISCH_TAC THEN
      x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
      x64_ov_write_rm_tac (MATCH_MP_TAC X64_OVERLAY_FLAGS THEN FIRST_ASSUM ACCEPT_TAC);
      (* XSub *)
      x64_ov_read_op_tac THEN GEN_TAC THEN DISCH_TAC THEN
      x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
      x64_ov_write_rm_tac (MATCH_MP_TAC X64_OVERLAY_FLAGS THEN FIRST_ASSUM ACCEPT_TAC);
      (* XAnd *)
      x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
      x64_ov_read_op_tac THEN GEN_TAC THEN DISCH_TAC THEN
      X_GEN_TAC `af:bool` THEN
      POP_ASSUM (MP_TAC o SPEC `af:bool`) THEN DISCH_TAC THEN
      x64_ov_write_rm_tac (MATCH_MP_TAC X64_OVERLAY_FLAGS THEN FIRST_ASSUM ACCEPT_TAC);
      (* XOr *)
      x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
      x64_ov_read_op_tac THEN GEN_TAC THEN DISCH_TAC THEN
      X_GEN_TAC `af:bool` THEN
      POP_ASSUM (MP_TAC o SPEC `af:bool`) THEN DISCH_TAC THEN
      x64_ov_write_rm_tac (MATCH_MP_TAC X64_OVERLAY_FLAGS THEN FIRST_ASSUM ACCEPT_TAC);
      (* XXor *)
      x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
      x64_ov_read_op_tac THEN GEN_TAC THEN DISCH_TAC THEN
      X_GEN_TAC `af:bool` THEN
      POP_ASSUM (MP_TAC o SPEC `af:bool`) THEN DISCH_TAC THEN
      x64_ov_write_rm_tac (MATCH_MP_TAC X64_OVERLAY_FLAGS THEN FIRST_ASSUM ACCEPT_TAC)];
    (* XCmp *)
    x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
    x64_ov_read_op_tac THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `x64_set_flags s (x64_sub_flags v v' (w64_sub v v'))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_FLAGS THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    (* XIMul *)
    x64_ov_read_rm_tac THEN GEN_TAC THEN DISCH_TAC THEN
    x64_ov_read_op_tac THEN GEN_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_OVERLAY_UNDEF_PRODUCT THEN
    MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `x64_set_reg s a0 (w64_mul v v')`; `k:x64_data->bool`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    (* XMul *)
    POP_ASSUM MP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `x64_regs t = x64_regs s` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN UNDISCH_TAC `x64_data_overlay image s t` THEN
      REWRITE_TAC[x64_data_overlay] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    x64_ov_read_rm_tac THEN GEN_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_OVERLAY_UNDEF_PRODUCT THEN
    MAP_EVERY EXISTS_TAC
      [`image:word64->byte8 option`;
       `x64_set_reg (x64_set_reg s RAX (W64 (U64 (x64_regs s RAX) * U64 v))) RDX (W64 ((U64 (x64_regs s RAX) * U64 v) DIV WORD64_MOD))`;
       `k:x64_data->bool`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_REG THEN MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    (* XShift *)
    x64_ov_read_rm_tac THEN GEN_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `x64_shift_count t a2 = x64_shift_count s a2` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC X64_OVERLAY_SHIFT_COUNT THEN
      EXISTS_TAC `image:word64->byte8 option` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THENL
     [x64_ov_write_rm_tac (FIRST_ASSUM ACCEPT_TAC);
      X_GEN_TAC `cf:bool` THEN X_GEN_TAC `af:bool` THEN X_GEN_TAC `ofl:bool` THEN
      POP_ASSUM (MP_TAC o SPECL [`cf:bool`; `af:bool`; `ofl:bool`]) THEN DISCH_TAC THEN
      x64_ov_write_rm_tac (MATCH_MP_TAC X64_OVERLAY_FLAGS THEN FIRST_ASSUM ACCEPT_TAC)];
    (* XCmov *)
    x64_ov_read_rm_tac THEN GEN_TAC THEN
    SUBGOAL_THEN `x64_regs t = x64_regs s /\ x64_stat t = x64_stat s` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `x64_data_overlay image s t` THEN REWRITE_TAC[x64_data_overlay] THEN
      STRIP_TAC THEN CONJ_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `x64_set_reg s a1 (if x64_test_cond a0 (x64_stat s) then v else x64_regs s a1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    (* XPush *)
    x64_ov_read_op_tac THEN GEN_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `x64_regs t = x64_regs s` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN UNDISCH_TAC `x64_data_overlay image s t` THEN
      REWRITE_TAC[x64_data_overlay] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC X64_OVERLAY_WRITE_MEM THEN
    MAP_EVERY EXISTS_TAC
      [`image:word64->byte8 option`; `s:x64_data`;
       `\d2. (k:x64_data->bool) (x64_set_reg d2 RSP (w64_sub (x64_regs s RSP) (W64 8)))`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `x64_set_reg x RSP (w64_sub (x64_regs s RSP) (W64 8))` THEN
      CONJ_TAC THENL [MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    (* XPop *)
    POP_ASSUM MP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `x64_regs t = x64_regs s` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN UNDISCH_TAC `x64_data_overlay image s t` THEN
      REWRITE_TAC[x64_data_overlay] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    x64_ov_read_mem_tac THEN GEN_TAC THEN DISCH_TAC THEN
    x64_ov_write_rm_tac (MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC);
    (* XJump *)
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x64_data` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XJumpIf *)
    SUBGOAL_THEN `x64_stat t = x64_stat s` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN UNDISCH_TAC `x64_data_overlay image s t` THEN
      REWRITE_TAC[x64_data_overlay] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x64_data` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x64_data` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* XCall *)
    POP_ASSUM MP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `x64_regs t = x64_regs s` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN UNDISCH_TAC `x64_data_overlay image s t` THEN
      REWRITE_TAC[x64_data_overlay] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC X64_OVERLAY_WRITE_MEM THEN
    MAP_EVERY EXISTS_TAC
      [`image:word64->byte8 option`;
       `x64_set_reg s RSP (w64_sub (x64_regs s RSP) (W64 8))`;
       `\d1. (j:word64->x64_data->bool) ((ls:(num list)->word64) a) d1`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:x64_data` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    (* XRet *)
    POP_ASSUM MP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `x64_regs t = x64_regs s` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN UNDISCH_TAC `x64_data_overlay image s t` THEN
      REWRITE_TAC[x64_data_overlay] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    x64_ov_read_mem_tac THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `x64_set_reg s RSP (w64_add (x64_regs s RSP) (W64 8))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_REG THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64LoadedExecution.v` — Lifting Static Execution to Physical     *)
(* Instruction Fetch and Decoding from Live Memory                           *)
(* ------------------------------------------------------------------------- *)
let x64_current_bytes = new_recursive_definition num_RECURSION
 `(!(m:word64->byte8 option) p. x64_current_bytes m p 0 = ([]:byte8 list)) /\
  (!(m:word64->byte8 option) p n. x64_current_bytes m p (SUC n) =
     match m p with
     | SOME b -> CONS b (x64_current_bytes m (w64_add p (W64 1)) n)
     | NONE -> [])`;;

let X64_CURRENT_BYTES_PREFIX = prove
 (`!xs n m p.
     x64_bytes_at m p xs /\ LENGTH xs <= n ==>
     ?rest. x64_current_bytes m p n = APPEND xs rest`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; x64_bytes_at; APPEND] THENL
   [DISCH_TAC THEN EXISTS_TAC `x64_current_bytes m p n` THEN REFL_TAC;
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
      (SPEC `n:num` num_CASES) THENL
     [REWRITE_TAC[LE; NOT_SUC];
      REWRITE_TAC[LE_SUC; x64_current_bytes] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL [`k:num`; `m:word64->byte8 option`; `w64_add p (W64 1)`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN (X_CHOOSE_THEN `rest:byte8 list` SUBST1_TAC) THEN
      EXISTS_TAC `rest:byte8 list` THEN REFL_TAC]]);;

let x64_loaded_fetch = new_definition
 `x64_loaded_fetch (decode:word64->byte8 list->(x64_instr#num) option)
                   (m:word64->byte8 option) (p:word64) =
    match decode p (x64_current_bytes m p 15) with
    | SOME (op, n) -> SOME (op, w64_offset p n)
    | NONE -> NONE`;;

let x64_encoded = new_definition
 `x64_encoded (image:word64->byte8 option)
              (decode:word64->byte8 list->(x64_instr#num) option)
              (p:word64) (ins:x64_instr) (npc:word64) <=>
    ?bs. 0 < LENGTH bs /\ LENGTH bs <= 15 /\
         x64_bytes_at image p bs /\
         npc = w64_offset p (LENGTH bs) /\
         (!suffix. decode p (APPEND bs suffix) = SOME (ins, LENGTH bs))`;;

let x64_image_encoding = new_definition
 `x64_image_encoding image decode exe <=>
    !p ins npc. x64_fetch exe p = SOME (ins, npc) ==> x64_encoded image decode p ins npc`;;

let X64_LOADED_FETCH_AGREES = prove
 (`!image decode m p ins npc.
     x64_loaded_image image m /\ x64_encoded image decode p ins npc ==>
     x64_loaded_fetch decode m p = SOME (ins, npc)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loaded_image; x64_encoded; x64_loaded_fetch] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bs:byte8 list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `x64_bytes_at m p bs` ASSUME_TAC THENL
   [REWRITE_TAC[X64_BYTES_AT_INDEX] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `x64_bytes_at image p bs` THEN REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC (SPECL [`bs:byte8 list`; `15`; `m:word64->byte8 option`; `p:word64`]
            X64_CURRENT_BYTES_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `rest:byte8 list` SUBST1_TAC) THEN
  ASM_REWRITE_TAC[]);;

let x64_loaded_step = new_definition
 `x64_loaded_step labels decode Q s <=>
    x64_step_all (MK_x64_exec labels (x64_loaded_fetch decode (x64_dmem (x64_machine s)))) Q s`;;

let X64_LOADED_STEP_MONO = prove
 (`!labels decode P Q.
     (!s. P s ==> Q s) ==>
     (!s. x64_loaded_step labels decode P s ==> x64_loaded_step labels decode Q s)`,
  REWRITE_TAC[x64_loaded_step] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`MK_x64_exec labels (x64_loaded_fetch decode (x64_dmem (x64_machine s)))`;
                 `P:x64_state->bool`; `Q:x64_state->bool`] X64_STEP_ALL_MONO) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* Knaster-Tarski inductive loaded reachability (`LoadedEventually`) *)
let x64_loaded_ev = new_definition
 `x64_loaded_ev labels decode Q s <=>
    !R. (!t. Q t ==> R t) /\ (!t. x64_loaded_step labels decode R t ==> R t) ==> R s`;;

let X64_LOADED_EV_BASE = prove
 (`!labels decode Q s. Q s ==> x64_loaded_ev labels decode Q s`,
  REWRITE_TAC[x64_loaded_ev] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT1 h) THEN FIRST_ASSUM ACCEPT_TAC));;

let X64_LOADED_EV_INDUCT = prove
 (`!labels decode Q R.
     (!t. Q t ==> R t) /\ (!t. x64_loaded_step labels decode R t ==> R t) ==>
     (!s. x64_loaded_ev labels decode Q s ==> R s)`,
  REWRITE_TAC[x64_loaded_ev] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_THEN (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC));;

let X64_LOADED_EV_STEP = prove
 (`!labels decode Q s.
     x64_loaded_step labels decode (x64_loaded_ev labels decode Q) s ==>
     x64_loaded_ev labels decode Q s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[x64_loaded_ev] THEN
  GEN_TAC THEN DISCH_THEN (fun h ->
    MATCH_MP_TAC (CONJUNCT2 h) THEN
    MP_TAC (SPECL [`labels:(num list)->word64`;
                   `decode:word64->byte8 list->(x64_instr#num) option`;
                   `x64_loaded_ev labels decode Q`; `R:x64_state->bool`]
              X64_LOADED_STEP_MONO) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC X64_LOADED_EV_INDUCT THEN ACCEPT_TAC h;
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]));;

let x64_lifted = new_definition
 `x64_lifted image P (t:x64_state) <=> ?s. P s /\ x64_state_overlay image s t`;;

let X64_LOADED_STEP_SIMULATION = prove
 (`!image decode exe P s t.
     x64_image_encoding image decode exe /\
     x64_state_overlay image s t /\
     x64_step_all exe P s ==>
     x64_loaded_step (x64_labels exe) decode (x64_lifted image P) t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_image_encoding; x64_state_overlay; x64_step_all; x64_loaded_step;
              x64_labels; x64_fetch] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC)) THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p:x64_instr#word64` ASSUME_TAC)
    (ISPEC `x64_fetch exe (x64_pc s)` (cases "option")) THENL
   [UNDISCH_TAC `(match x64_fetch exe (x64_pc s) with NONE -> F | SOME (ins, npc) ->
                   x64_interp_all (x64_labels exe) npc ins (x64_machine s)
                     (\d'. P (MK_x64_state d' npc)) (\tgt d'. P (MK_x64_state d' tgt)))` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC (ISPEC `p:x64_instr#word64` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `ins:x64_instr` (X_CHOOSE_THEN `npc:word64` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `x64_loaded_image image (x64_dmem (x64_machine t))` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_OVERLAY_LOADED THEN EXISTS_TAC `x64_dmem (x64_machine s)` THEN
    UNDISCH_TAC `x64_data_overlay image (x64_machine s) (x64_machine t)` THEN
    REWRITE_TAC[x64_data_overlay] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_loaded_fetch decode (x64_dmem (x64_machine t)) (x64_pc t) = SOME (ins, npc)`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `x64_pc t = x64_pc s` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC X64_LOADED_FETCH_AGREES THEN
    EXISTS_TAC `image:word64->byte8 option` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_INTERP_OVERLAY THEN
  MAP_EVERY EXISTS_TAC
    [`image:word64->byte8 option`; `x64_machine s`;
     `\d'. (P:x64_state->bool) (MK_x64_state d' npc)`;
     `\tgt d'. (P:x64_state->bool) (MK_x64_state d' tgt)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    MAP_EVERY X_GEN_TAC [`x:x64_data`; `y:x64_data`] THEN STRIP_TAC THEN
    REWRITE_TAC[x64_lifted] THEN EXISTS_TAC `MK_x64_state x npc` THEN
    ASM_REWRITE_TAC[x64_state_overlay; x64_pc; x64_machine];
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    MAP_EVERY X_GEN_TAC [`tgt:word64`; `x:x64_data`; `y:x64_data`] THEN STRIP_TAC THEN
    REWRITE_TAC[x64_lifted] THEN EXISTS_TAC `MK_x64_state x tgt` THEN
    ASM_REWRITE_TAC[x64_state_overlay; x64_pc; x64_machine];
    UNDISCH_TAC `(match x64_fetch exe (x64_pc s) with NONE -> F | SOME (ins, npc) ->
                   x64_interp_all (x64_labels exe) npc ins (x64_machine s)
                     (\d'. P (MK_x64_state d' npc)) (\tgt d'. P (MK_x64_state d' tgt)))` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

let X64_LOADED_EXECUTION = prove
 (`!image decode exe P Q s t.
     x64_image_encoding image decode exe /\
     (!x y. P x /\ x64_state_overlay image x y ==> Q y) /\
     x64_state_overlay image s t /\
     x64_ev exe P s ==>
     x64_loaded_ev (x64_labels exe) decode Q t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  UNDISCH_TAC `x64_state_overlay image s t` THEN
  SPEC_TAC (`t:x64_state`, `t:x64_state`) THEN
  UNDISCH_TAC `x64_ev exe P s` THEN
  SPEC_TAC (`s:x64_state`, `s:x64_state`) THEN
  MATCH_MP_TAC X64_EV_INDUCT THEN CONJ_TAC THENL
   [X_GEN_TAC `s0:x64_state` THEN DISCH_TAC THEN
    X_GEN_TAC `t0:x64_state` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_LOADED_EV_BASE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s0:x64_state` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `s0:x64_state` THEN DISCH_TAC THEN
    X_GEN_TAC `t0:x64_state` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_LOADED_EV_STEP THEN
    MP_TAC (SPECL [`x64_labels exe`; `decode:word64->byte8 list->(x64_instr#num) option`;
                   `x64_lifted image (\x. !u. x64_state_overlay image x u ==> x64_loaded_ev (x64_labels exe) decode Q u)`;
                   `x64_loaded_ev (x64_labels exe) decode Q`]
              X64_LOADED_STEP_MONO) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[x64_lifted] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC X64_LOADED_STEP_SIMULATION THEN
      EXISTS_TAC `s0:x64_state` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_LOADED_FROM_HIDDEN = prove
 (`!image decode exe P Q d p.
     x64_image_encoding image decode exe /\
     x64_loaded_image image (x64_dmem d) /\
     (!x y. P x /\ x64_state_overlay image x y ==> Q y) /\
     x64_ev exe P (MK_x64_state (x64_hidden image d) p) ==>
     x64_loaded_ev (x64_labels exe) decode Q (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_LOADED_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`image:word64->byte8 option`; `P:x64_state->bool`;
     `MK_x64_state (x64_hidden image d) p`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[x64_state_overlay; x64_pc; x64_machine] THEN
  MATCH_MP_TAC X64_HIDDEN_OVERLAY THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_loaded_execution_theorems =
 [ "X64_OVERLAY_ADDR", X64_OVERLAY_ADDR;
   "X64_OVERLAY_SHIFT_COUNT", X64_OVERLAY_SHIFT_COUNT;
   "X64_OVERLAY_READ_MEM", X64_OVERLAY_READ_MEM;
   "X64_OVERLAY_READ_RM", X64_OVERLAY_READ_RM;
   "X64_OVERLAY_READ_OP", X64_OVERLAY_READ_OP;
   "X64_OVERLAY_WRITE_MEM", X64_OVERLAY_WRITE_MEM;
   "X64_OVERLAY_WRITE_RM", X64_OVERLAY_WRITE_RM;
   "X64_OVERLAY_UNDEF_PRODUCT", X64_OVERLAY_UNDEF_PRODUCT;
   "X64_INTERP_OVERLAY", X64_INTERP_OVERLAY;
   "X64_CURRENT_BYTES_PREFIX", X64_CURRENT_BYTES_PREFIX;
   "X64_LOADED_FETCH_AGREES", X64_LOADED_FETCH_AGREES;
   "X64_LOADED_STEP_MONO", X64_LOADED_STEP_MONO;
   "X64_LOADED_EV_BASE", X64_LOADED_EV_BASE;
   "X64_LOADED_EV_INDUCT", X64_LOADED_EV_INDUCT;
   "X64_LOADED_EV_STEP", X64_LOADED_EV_STEP;
   "X64_LOADED_STEP_SIMULATION", X64_LOADED_STEP_SIMULATION;
   "X64_LOADED_EXECUTION", X64_LOADED_EXECUTION;
   "X64_LOADED_FROM_HIDDEN", X64_LOADED_FROM_HIDDEN ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 loaded execution theorem: " ^ name);
      Printf.printf "[X64 LOADED EXECUTION VERIFIED] %s\n%!" name)
    x64_loaded_execution_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_loaded_execution";;
