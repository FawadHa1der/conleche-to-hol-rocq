(* ========================================================================= *)
(* x64_semantics.ml: Genuine scalar x64 operational semantics, byte-memory   *)
(* frames, binary instruction lowering, and concrete System V ABI proofs     *)
(* in HOL Light (`X64.v`, `X64Memory.v`, `X64Layout.v`, `X64CompilerBin.v`,  *)
(* `X64Abi.v`).                                                              *)
(*                                                                           *)
(* - 16 fixed-width 64-bit registers (`word64`)                              *)
(* - Byte-addressed little-endian memory (`word64 -> byte8 option`)          *)
(* - Universal nondeterminism for undefined flags (`x64_effect` / `x64_all`) *)
(* - Zero checker primitives in the ISA                                      *)
(* - Exact 3 standard HOL Light axioms                                       *)
(* ========================================================================= *)
open X64_words;;

let reg16_INDUCT, reg16_RECURSION = define_type
  "reg16 = RAX | RBX | RCX | RDX | RSI | RDI | RSP | RBP
         | R8  | R9  | R10 | R11 | R12 | R13 | R14 | R15";;

let x64_flags_INDUCT, x64_flags_RECURSION = define_type
  "x64_flags = MK_flags bool bool bool bool bool bool";;

let fl_cf  = new_recursive_definition x64_flags_RECURSION `fl_cf  (MK_flags c p a z s ov) = c`;;
let fl_pf  = new_recursive_definition x64_flags_RECURSION `fl_pf  (MK_flags c p a z s ov) = p`;;
let fl_af  = new_recursive_definition x64_flags_RECURSION `fl_af  (MK_flags c p a z s ov) = a`;;
let fl_zf  = new_recursive_definition x64_flags_RECURSION `fl_zf  (MK_flags c p a z s ov) = z`;;
let fl_sf  = new_recursive_definition x64_flags_RECURSION `fl_sf  (MK_flags c p a z s ov) = s`;;
let fl_ofl = new_recursive_definition x64_flags_RECURSION `fl_ofl (MK_flags c p a z s ov) = ov`;;

let x64_cond_INDUCT, x64_cond_RECURSION = define_type
  "x64_cond = CO | CNO | CB | CAE | CE | CNE | CBE | CA
            | CS | CNS | CP | CNP | CL | CGE | CLE | CG";;

let x64_test_cond = new_recursive_definition x64_cond_RECURSION
 `(x64_test_cond CO  f <=> fl_ofl f) /\
  (x64_test_cond CNO f <=> ~fl_ofl f) /\
  (x64_test_cond CB  f <=> fl_cf f) /\
  (x64_test_cond CAE f <=> ~fl_cf f) /\
  (x64_test_cond CE  f <=> fl_zf f) /\
  (x64_test_cond CNE f <=> ~fl_zf f) /\
  (x64_test_cond CBE f <=> fl_cf f \/ fl_zf f) /\
  (x64_test_cond CA  f <=> ~fl_cf f /\ ~fl_zf f) /\
  (x64_test_cond CS  f <=> fl_sf f) /\
  (x64_test_cond CNS f <=> ~fl_sf f) /\
  (x64_test_cond CP  f <=> fl_pf f) /\
  (x64_test_cond CNP f <=> ~fl_pf f) /\
  (x64_test_cond CL  f <=> ~(fl_sf f <=> fl_ofl f)) /\
  (x64_test_cond CGE f <=> (fl_sf f <=> fl_ofl f)) /\
  (x64_test_cond CLE f <=> ~(fl_sf f <=> fl_ofl f) \/ fl_zf f) /\
  (x64_test_cond CG  f <=> ~fl_zf f /\ (fl_sf f <=> fl_ofl f))`;;

let x64_flags_from_result = new_definition
 `x64_flags_from_result v c a ov =
    MK_flags c (bit_parity_n 8 (U64 v)) a (U64 v = 0) (w64_msb v) ov`;;

let x64_add_flags = new_definition
 `x64_add_flags a b v =
    x64_flags_from_result v
      (~(U64 v = U64 a + U64 b))
      (~(U64 v MOD 16 = U64 a MOD 16 + U64 b MOD 16))
      ((w64_msb a <=> w64_msb b) /\ ~(w64_msb v <=> w64_msb a))`;;

let x64_sub_flags = new_definition
 `x64_sub_flags a b v =
    x64_flags_from_result v
      (~(U64 v = U64 a - U64 b))
      (~(U64 v MOD 16 = U64 a MOD 16 - U64 b MOD 16))
      (~(w64_msb a <=> w64_msb b) /\ ~(w64_msb v <=> w64_msb a))`;;

(* Registers and byte-addressed little-endian memory *)
let put_reg = new_definition
 `put_reg (rs:reg16->word64) r v q = if q = r then v else rs q`;;

let PUT_REG_SAME = prove
 (`!rs r v. put_reg rs r v r = v`,
  REWRITE_TAC[put_reg]);;

let PUT_REG_OTHER = prove
 (`!rs r q v. ~(q = r) ==> put_reg rs r v q = rs q`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[put_reg]);;

let put_byte = new_definition
 `put_byte (m:word64->byte8 option) a b q = if q = a then SOME b else m q`;;

let PUT_BYTE_SAME = prove
 (`!m a b. put_byte m a b a = SOME b`,
  REWRITE_TAC[put_byte]);;

let PUT_BYTE_OTHER = prove
 (`!m a q b. ~(q = a) ==> put_byte m a b q = m q`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[put_byte]);;

let x64_load = new_recursive_definition num_RECURSION
 `(!m a. x64_load 0 m a = SOME 0) /\
  (!n m a. x64_load (SUC n) m a =
     match m a, x64_load n m (w64_add a (W64 1)) with
     | SOME b, SOME v -> SOME (U8 b + 256 * v)
     | _ -> NONE)`;;

let x64_store = new_recursive_definition num_RECURSION
 `(!m a v. x64_store 0 m a v = m) /\
  (!n m a v. x64_store (SUC n) m a v =
     x64_store n (put_byte m a (B8 v)) (w64_add a (W64 1)) (v DIV 256))`;;

let x64_byte_at = new_recursive_definition num_RECURSION
 `(!v. x64_byte_at 0 v = B8 v) /\
  (!j v. x64_byte_at (SUC j) v = x64_byte_at j (v DIV 256))`;;

let bytes_modulus = new_recursive_definition num_RECURSION
 `(bytes_modulus 0 = 1) /\
  (!n. bytes_modulus (SUC n) = 256 * bytes_modulus n)`;;

let BYTES_MODULUS_POS = prove
 (`!n. 0 < bytes_modulus n /\ ~(bytes_modulus n = 0)`,
  INDUCT_TAC THEN REWRITE_TAC[bytes_modulus] THENL
   [CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[LT_NZ; MULT_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV]);;

let BYTES_MODULUS_8 = prove
 (`bytes_modulus 8 = WORD64_MOD`,
  REWRITE_TAC[WORD64_MOD; num_CONV `8`; num_CONV `7`; num_CONV `6`; num_CONV `5`;
              num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; bytes_modulus] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_STORE_OUTSIDE = prove
 (`!n m a v q. (!j. j < n ==> ~(q = w64_offset a j)) ==> x64_store n m a v q = m q`,
  INDUCT_TAC THEN REWRITE_TAC[x64_store] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_store n (put_byte m a (B8 v)) (w64_add a (W64 1)) (v DIV 256) q =
                put_byte m a (B8 v) q` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[W64_OFFSET_SUC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LT_SUC];
    MATCH_MP_TAC PUT_BYTE_OTHER THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LT_0; W64_OFFSET_0]]);;

let X64_STORE_AT = prove
 (`!n m a v j. j < n /\ n <= WORD64_MOD ==>
     x64_store n m a v (w64_offset a j) = SOME (x64_byte_at j v)`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; REWRITE_TAC[x64_store]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `j':num` SUBST_ALL_TAC) (SPEC `j:num` num_CASES) THENL
   [REWRITE_TAC[x64_byte_at; W64_OFFSET_0] THEN
    SUBGOAL_THEN `x64_store n (put_byte m a (B8 v)) (w64_add a (W64 1)) (v DIV 256) a =
                  put_byte m a (B8 v) a` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[W64_OFFSET_SUC] THEN
      PURE_ONCE_REWRITE_TAC[TAUT `~p <=> (p ==> F)`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `0 = SUC i` (fun th -> MP_TAC (SYM th) THEN REWRITE_TAC[NOT_SUC]) THEN
      MATCH_MP_TAC W64_OFFSET_INJ THEN EXISTS_TAC `a:word64` THEN
      REWRITE_TAC[WORD64_MOD_POS; W64_OFFSET_0] THEN CONJ_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `SUC n` THEN
        ASM_REWRITE_TAC[LT_SUC];
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[PUT_BYTE_SAME]];
    REWRITE_TAC[x64_byte_at; GSYM W64_OFFSET_SUC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM LT_SUC] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `SUC n` THEN
      ASM_REWRITE_TAC[LE; LE_REFL]]]);;

let MOD_MULT_256 = prove
 (`!v m. ~(m = 0) ==> v MOD 256 + 256 * ((v DIV 256) MOD m) = v MOD (256 * m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(256 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(256 * m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC (SPECL [`v:num`; `256`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (fun eq1 ->
    MP_TAC (SPECL [`v DIV 256`; `m:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (fun eq2 ->
      SUBGOAL_THEN `v = ((v DIV 256) DIV m) * (256 * m) + (v MOD 256 + 256 * ((v DIV 256) MOD m))`
        ASSUME_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [eq1] THEN
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [eq2] THEN
        REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_AC; ADD_AC];
        ALL_TAC]) ASSUME_TAC)) ASSUME_TAC) THEN
  SUBGOAL_THEN `v MOD 256 + 256 * ((v DIV 256) MOD m) < 256 * m` ASSUME_TAC THENL
   [SUBGOAL_THEN `!p q. p < 256 /\ q < m ==> p + 256 * q < 256 * m`
      (fun h -> MATCH_MP_TAC h THEN ASM_REWRITE_TAC[]) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (fun hq -> MP_TAC (REWRITE_RULE[LT_EXISTS] hq) THEN
                 DISCH_THEN (X_CHOOSE_THEN `r:num` SUBST1_TAC))) THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `256 + 256 * q` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[LT_ADD_RCANCEL];
      GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
      REWRITE_TAC[LE_ADD_LCANCEL; LE_ADD; LE_ADDR]];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `(v DIV 256) DIV m` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_LOAD_CELLS = prove
 (`!n m a v. (!j. j < n ==> m (w64_offset a j) = SOME (x64_byte_at j v)) ==>
     x64_load n m a = SOME (v MOD bytes_modulus n)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[x64_load; bytes_modulus; MOD_1]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    REWRITE_TAC[x64_load; bytes_modulus] THEN
    SUBGOAL_THEN `(m:word64->byte8 option) (a:word64) = SOME (B8 v)` ASSUME_TAC THENL
     [MP_TAC (SPEC `0` h) THEN REWRITE_TAC[LT_0; W64_OFFSET_0; x64_byte_at] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_load n m (w64_add a (W64 1)) = SOME ((v DIV 256) MOD bytes_modulus n)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC (SPEC `SUC j` h) THEN
      ASM_REWRITE_TAC[LT_SUC; W64_OFFSET_SUC; x64_byte_at] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[U8_B8; BYTE8_MOD] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MOD_MULT_256 THEN REWRITE_TAC[BYTES_MODULUS_POS]));;

let X64_LOAD_STORE = prove
 (`!n m a v. n <= WORD64_MOD ==> x64_load n (x64_store n m a v) a = SOME (v MOD bytes_modulus n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_LOAD_CELLS THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_STORE_AT THEN ASM_REWRITE_TAC[]);;

let X64_LOAD_STORE_WORD = prove
 (`!m a v. x64_load 8 (x64_store 8 m a (U64 v)) a = SOME (U64 v)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `8 <= WORD64_MOD` ASSUME_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SIMP_TAC[X64_LOAD_STORE; BYTES_MODULUS_8] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT]);;

(* Machine data, state, and effect tree (with universal undefined-flag nondeterminism) *)
let x64_data_INDUCT, x64_data_RECURSION = define_type
  "x64_data = MK_x64_data (reg16->word64) x64_flags (word64->byte8 option)";;

let x64_regs  = new_recursive_definition x64_data_RECURSION `x64_regs  (MK_x64_data rs fl mem) = rs`;;
let x64_stat  = new_recursive_definition x64_data_RECURSION `x64_stat  (MK_x64_data rs fl mem) = fl`;;
let x64_dmem  = new_recursive_definition x64_data_RECURSION `x64_dmem  (MK_x64_data rs fl mem) = mem`;;

let x64_set_reg   = new_definition `x64_set_reg   d r v = MK_x64_data (put_reg (x64_regs d) r v) (x64_stat d) (x64_dmem d)`;;
let x64_set_flags = new_definition `x64_set_flags d f   = MK_x64_data (x64_regs d) f (x64_dmem d)`;;
let x64_set_mem   = new_definition `x64_set_mem   d m   = MK_x64_data (x64_regs d) (x64_stat d) m`;;

let x64_state_INDUCT, x64_state_RECURSION = define_type
  "x64_state = MK_x64_state x64_data word64";;

let x64_machine = new_recursive_definition x64_state_RECURSION `x64_machine (MK_x64_state d pc) = d`;;
let x64_pc      = new_recursive_definition x64_state_RECURSION `x64_pc      (MK_x64_state d pc) = pc`;;

(* Kraken scalar x64 instruction set *)
let x64_scale_INDUCT, x64_scale_RECURSION = define_type
  "x64_scale = Sc1 | Sc2 | Sc4 | Sc8";;

let x64_scale_val = new_recursive_definition x64_scale_RECURSION
 `(x64_scale_val Sc1 = 1) /\ (x64_scale_val Sc2 = 2) /\
  (x64_scale_val Sc4 = 4) /\ (x64_scale_val Sc8 = 8)`;;

let x64_addr_INDUCT, x64_addr_RECURSION = define_type
  "x64_addr = MK_addr reg16 ((reg16 # x64_scale) option) word64";;

let x64_eval_addr = new_recursive_definition x64_addr_RECURSION
 `x64_eval_addr d (MK_addr b idx disp) =
    W64 (U64 (x64_regs d b) + U64 disp +
         match idx with NONE -> 0 | SOME (r, sc) -> x64_scale_val sc * U64 (x64_regs d r))`;;

let x64_rm_INDUCT, x64_rm_RECURSION = define_type
  "x64_rm = XReg reg16 | XMem x64_addr";;

let x64_opnd_INDUCT, x64_opnd_RECURSION = define_type
  "x64_opnd = XRM x64_rm | XImm word64";;

let x64_cnt_INDUCT, x64_cnt_RECURSION = define_type
  "x64_cnt = XCLow | XCImm num";;

let x64_bin_INDUCT, x64_bin_RECURSION = define_type
  "x64_bin = XAdd | XSub | XAnd | XOr | XXor";;

let x64_shift_INDUCT, x64_shift_RECURSION = define_type
  "x64_shift = XShl | XShr | XSar";;

let x64_instr_INDUCT, x64_instr_RECURSION = define_type
  "x64_instr = XMov64 x64_rm x64_opnd
             | XMov32 x64_rm x64_rm
             | XMovZX8 reg16 x64_addr
             | XMov8 x64_addr reg16
             | XLea reg16 x64_addr
             | XBin x64_bin x64_rm x64_opnd
             | XCmp x64_rm x64_opnd
             | XIMul reg16 x64_opnd
             | XMul x64_rm
             | XShift x64_shift x64_rm x64_cnt
             | XCmov x64_cond reg16 x64_rm
             | XPush x64_opnd
             | XPop x64_rm
             | XJump (num list)
             | XJumpIf x64_cond (num list)
             | XCall (num list)
             | XRet";;

(* Predicate-transformer operational semantics (universal over undefined flags,
   rejecting unmapped/external memory accesses, matching Kraken Effects.All) *)
let x64_read_mem_all = new_definition
 `x64_read_mem_all n d a k <=>
    match x64_load n (x64_dmem d) a with
    | SOME v -> k (W64 v) d
    | NONE -> F`;;

let x64_write_mem_all = new_definition
 `x64_write_mem_all n d a v k <=>
    match x64_load n (x64_dmem d) a with
    | SOME old -> k (x64_set_mem d (x64_store n (x64_dmem d) a (U64 v)))
    | NONE -> F`;;

let x64_read_rm_all = new_recursive_definition x64_rm_RECURSION
 `(!n d r k. x64_read_rm_all n d (XReg r) k <=> k (W64 (U64 (x64_regs d r) MOD bytes_modulus n)) d) /\
  (!n d a k. x64_read_rm_all n d (XMem a) k <=> x64_read_mem_all n d (x64_eval_addr d a) k)`;;

let x64_read_op_all = new_recursive_definition x64_opnd_RECURSION
 `(!d r k. x64_read_op_all d (XRM r) k <=> x64_read_rm_all 8 d r k) /\
  (!d w k. x64_read_op_all d (XImm w) k <=> k w d)`;;

let x64_write_rm_all = new_recursive_definition x64_rm_RECURSION
 `(!n d r v k. x64_write_rm_all n d (XReg r) v k <=>
     k (x64_set_reg d r (W64 (U64 v MOD bytes_modulus n)))) /\
  (!n d a v k. x64_write_rm_all n d (XMem a) v k <=>
     x64_write_mem_all n d (x64_eval_addr d a) v k)`;;

let x64_undef_product_all = new_definition
 `x64_undef_product_all d ovf k <=>
    !sf zf af pf. k (x64_set_flags d (MK_flags ovf pf af zf sf ovf))`;;

let x64_shift_count = new_recursive_definition x64_cnt_RECURSION
 `(!d. x64_shift_count d XCLow = U64 (x64_regs d RCX) MOD 64) /\
  (!d n. x64_shift_count d (XCImm n) = n MOD 64)`;;

let x64_interp_all = new_recursive_definition x64_instr_RECURSION
 `(!ls npc dst src d next jmp.
    x64_interp_all ls npc (XMov64 dst src) d next jmp <=>
      x64_read_op_all d src (\v d'. x64_write_rm_all 8 d' dst v next)) /\
  (!ls npc dst src d next jmp.
    x64_interp_all ls npc (XMov32 dst src) d next jmp <=>
      x64_read_rm_all 4 d src (\v d'. x64_write_rm_all 4 d' dst v next)) /\
  (!ls npc dst src d next jmp.
    x64_interp_all ls npc (XMovZX8 dst src) d next jmp <=>
      x64_read_mem_all 1 d (x64_eval_addr d src) (\v d'. next (x64_set_reg d' dst v))) /\
  (!ls npc dst src d next jmp.
    x64_interp_all ls npc (XMov8 dst src) d next jmp <=>
      x64_read_rm_all 1 d (XReg src) (\v d'. x64_write_mem_all 1 d' (x64_eval_addr d' dst) v next)) /\
  (!ls npc dst src d next jmp.
    x64_interp_all ls npc (XLea dst src) d next jmp <=>
      next (x64_set_reg d dst (x64_eval_addr d src))) /\
  (!ls npc op dst src d next jmp.
    x64_interp_all ls npc (XBin op dst src) d next jmp <=>
      match op with
      | XAdd -> x64_read_op_all d src (\a d1. x64_read_rm_all 8 d1 dst (\b d2.
                  let v = w64_add b a in
                  x64_write_rm_all 8 (x64_set_flags d2 (x64_add_flags a b v)) dst v next))
      | XSub -> x64_read_op_all d src (\a d1. x64_read_rm_all 8 d1 dst (\b d2.
                  let v = w64_sub b a in
                  x64_write_rm_all 8 (x64_set_flags d2 (x64_sub_flags b a v)) dst v next))
      | XAnd -> x64_read_rm_all 8 d dst (\a d1. x64_read_op_all d1 src (\b d2.
                  let v = w64_and a b in
                  !af. x64_write_rm_all 8 (x64_set_flags d2 (x64_flags_from_result v F af F)) dst v next))
      | XOr  -> x64_read_rm_all 8 d dst (\a d1. x64_read_op_all d1 src (\b d2.
                  let v = w64_or a b in
                  !af. x64_write_rm_all 8 (x64_set_flags d2 (x64_flags_from_result v F af F)) dst v next))
      | XXor -> x64_read_rm_all 8 d dst (\a d1. x64_read_op_all d1 src (\b d2.
                  let v = w64_xor a b in
                  !af. x64_write_rm_all 8 (x64_set_flags d2 (x64_flags_from_result v F af F)) dst v next))) /\
  (!ls npc a b d next jmp.
    x64_interp_all ls npc (XCmp a b) d next jmp <=>
      x64_read_rm_all 8 d a (\va d1. x64_read_op_all d1 b (\vb d2.
        next (x64_set_flags d2 (x64_sub_flags va vb (w64_sub va vb)))))) /\
  (!ls npc dst src d next jmp.
    x64_interp_all ls npc (XIMul dst src) d next jmp <=>
      x64_read_rm_all 8 d (XReg dst) (\va d1. x64_read_op_all d1 src (\vb d2.
        let v = w64_mul va vb in
        x64_undef_product_all (x64_set_reg d2 dst v) (~(U64 v = U64 va * U64 vb)) next))) /\
  (!ls npc src d next jmp.
    x64_interp_all ls npc (XMul src) d next jmp <=>
      let va = x64_regs d RAX in
      x64_read_rm_all 8 d src (\vb d1.
        let prod = U64 va * U64 vb in
        x64_undef_product_all
          (x64_set_reg (x64_set_reg d1 RAX (W64 prod)) RDX (W64 (prod DIV WORD64_MOD)))
          (~(U64 (W64 prod) = prod)) next)) /\
  (!ls npc sh dst cnt d next jmp.
    x64_interp_all ls npc (XShift sh dst cnt) d next jmp <=>
      x64_read_rm_all 8 d dst (\va d1.
        let c = x64_shift_count d1 cnt in
        if c = 0 then x64_write_rm_all 8 d1 dst va next
        else
          let v = match sh with
                  | XShl -> w64_shl va (W64 c)
                  | XShr -> w64_shr va (W64 c)
                  | XSar -> w64_sar va (W64 c) in
          !cf af ofl. x64_write_rm_all 8 (x64_set_flags d1 (x64_flags_from_result v cf af ofl)) dst v next)) /\
  (!ls npc cc dst src d next jmp.
    x64_interp_all ls npc (XCmov cc dst src) d next jmp <=>
      x64_read_rm_all 8 d src (\v d1.
        next (x64_set_reg d1 dst (if x64_test_cond cc (x64_stat d1) then v else x64_regs d1 dst)))) /\
  (!ls npc src d next jmp.
    x64_interp_all ls npc (XPush src) d next jmp <=>
      x64_read_op_all d src (\v d1.
        let sp = w64_sub (x64_regs d1 RSP) (W64 8) in
        x64_write_mem_all 8 d1 sp v (\d2. next (x64_set_reg d2 RSP sp)))) /\
  (!ls npc dst d next jmp.
    x64_interp_all ls npc (XPop dst) d next jmp <=>
      let sp = x64_regs d RSP in
      x64_read_mem_all 8 d sp (\v d1.
        x64_write_rm_all 8 (x64_set_reg d1 RSP (w64_add sp (W64 8))) dst v next)) /\
  (!ls npc tgt d next jmp.
    x64_interp_all ls npc (XJump tgt) d next jmp <=> jmp (ls tgt) d) /\
  (!ls npc cc tgt d next jmp.
    x64_interp_all ls npc (XJumpIf cc tgt) d next jmp <=>
      if x64_test_cond cc (x64_stat d) then jmp (ls tgt) d else next d) /\
  (!ls npc tgt d next jmp.
    x64_interp_all ls npc (XCall tgt) d next jmp <=>
      let sp = w64_sub (x64_regs d RSP) (W64 8) in
      x64_write_mem_all 8 (x64_set_reg d RSP sp) sp npc (\d1. jmp (ls tgt) d1)) /\
  (!ls npc d next jmp.
    x64_interp_all ls npc XRet d next jmp <=>
      let sp = x64_regs d RSP in
      x64_read_mem_all 8 d sp (\v d1. jmp v (x64_set_reg d1 RSP (w64_add sp (W64 8)))))`;;

(* Executable: label map + fetch (address -> instruction * next_pc) *)
let x64_exec_INDUCT, x64_exec_RECURSION = define_type
  "x64_exec = MK_x64_exec ((num list)->word64) (word64->(x64_instr#word64) option)";;

let x64_labels = new_recursive_definition x64_exec_RECURSION `x64_labels (MK_x64_exec ls ft) = ls`;;
let x64_fetch  = new_recursive_definition x64_exec_RECURSION `x64_fetch  (MK_x64_exec ls ft) = ft`;;

let x64_step_all = new_definition
 `x64_step_all exe Q s <=>
    match x64_fetch exe (x64_pc s) with
    | NONE -> F
    | SOME (ins, npc) ->
        x64_interp_all (x64_labels exe) npc ins (x64_machine s)
          (\d'. Q (MK_x64_state d' npc))
          (\tgt d'. Q (MK_x64_state d' tgt))`;;

(* Monotonicity of predicate-transformer operational semantics *)
let X64_OPTION_CASES = prove
 (`!x:A option. x = NONE \/ (?a. x = SOME a)`,
  MATCH_MP_TAC option_INDUCT THEN MESON_TAC[]);;

let X64_READ_MEM_ALL_MONO = prove
 (`!n d a k1 k2. x64_read_mem_all n d a k1 ==>
     (!v d'. k1 v d' ==> k2 v d') ==> x64_read_mem_all n d a k2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_mem_all] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `v:num` SUBST1_TAC)
    (ISPEC `x64_load n (x64_dmem d) a` X64_OPTION_CASES) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_WRITE_MEM_ALL_MONO = prove
 (`!n d a v k1 k2. x64_write_mem_all n d a v k1 ==>
     (!d'. k1 d' ==> k2 d') ==> x64_write_mem_all n d a v k2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_write_mem_all] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `old:num` SUBST1_TAC)
    (ISPEC `x64_load n (x64_dmem d) a` X64_OPTION_CASES) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_READ_RM_ALL_MONO = prove
 (`!rm n d k1 k2. x64_read_rm_all n d rm k1 ==>
     (!v d'. k1 v d' ==> k2 v d') ==> x64_read_rm_all n d rm k2`,
  MATCH_MP_TAC x64_rm_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_rm_all] THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC X64_READ_MEM_ALL_MONO]);;

let X64_READ_OP_ALL_MONO = prove
 (`!op d k1 k2. x64_read_op_all d op k1 ==>
     (!v d'. k1 v d' ==> k2 v d') ==> x64_read_op_all d op k2`,
  MATCH_MP_TAC x64_opnd_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_op_all] THENL
   [MATCH_ACCEPT_TAC X64_READ_RM_ALL_MONO;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_WRITE_RM_ALL_MONO = prove
 (`!rm n d v k1 k2. x64_write_rm_all n d rm v k1 ==>
     (!d'. k1 d' ==> k2 d') ==> x64_write_rm_all n d rm v k2`,
  MATCH_MP_TAC x64_rm_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_write_rm_all] THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC X64_WRITE_MEM_ALL_MONO]);;

let X64_UNDEF_PRODUCT_ALL_MONO = prove
 (`!d ovf k1 k2. x64_undef_product_all d ovf k1 ==>
     (!d'. k1 d' ==> k2 d') ==> x64_undef_product_all d ovf k2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_undef_product_all] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let x64_mono_tac th =
  DISCH_THEN (fun h -> MATCH_MP_TAC (MATCH_MP th h)) THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV);;

let X64_INTERP_ALL_MONO = prove
 (`!ins ls npc d n1 n2 j1 j2.
     (!d'. n1 d' ==> n2 d') /\ (!t d'. j1 t d' ==> j2 t d') ==>
     x64_interp_all ls npc ins d n1 j1 ==> x64_interp_all ls npc ins d n2 j2`,
  MATCH_MP_TAC x64_instr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_interp_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN STRIP_TAC THENL
   [(* XMov64 *)
    x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[];
    (* XMov32 *)
    x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[];
    (* XMovZX8 *)
    x64_mono_tac X64_READ_MEM_ALL_MONO THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XMov8 *)
    x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_WRITE_MEM_ALL_MONO THEN ASM_REWRITE_TAC[];
    (* XLea *)
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XBin *)
    SPEC_TAC (`a0:x64_bin`, `bop:x64_bin`) THEN MATCH_MP_TAC x64_bin_INDUCT THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THENL
     [x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT GEN_TAC THEN
      x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
      x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[];
      x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT GEN_TAC THEN
      x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
      x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[];
      x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
      x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT GEN_TAC THEN
      DISCH_TAC THEN X_GEN_TAC `af:bool` THEN
      FIRST_X_ASSUM (MP_TAC o SPEC `af:bool`) THEN
      x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[];
      x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
      x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT GEN_TAC THEN
      DISCH_TAC THEN X_GEN_TAC `af:bool` THEN
      FIRST_X_ASSUM (MP_TAC o SPEC `af:bool`) THEN
      x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[];
      x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
      x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT GEN_TAC THEN
      DISCH_TAC THEN X_GEN_TAC `af:bool` THEN
      FIRST_X_ASSUM (MP_TAC o SPEC `af:bool`) THEN
      x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[]];
    (* XCmp *)
    x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XIMul *)
    x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_UNDEF_PRODUCT_ALL_MONO THEN ASM_REWRITE_TAC[];
    (* XMul *)
    x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_UNDEF_PRODUCT_ALL_MONO THEN ASM_REWRITE_TAC[];
    (* XShift *)
    SPEC_TAC (`a0:x64_shift`, `sh:x64_shift`) THEN MATCH_MP_TAC x64_shift_INDUCT THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[] THEN
    x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT GEN_TAC THEN
    (COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`cf:bool`; `af:bool`; `ofl:bool`] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL [`cf:bool`; `af:bool`; `ofl:bool`]) THEN
      x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[]]);
    (* XCmov *)
    x64_mono_tac X64_READ_RM_ALL_MONO THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XPush *)
    x64_mono_tac X64_READ_OP_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_WRITE_MEM_ALL_MONO THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XPop *)
    x64_mono_tac X64_READ_MEM_ALL_MONO THEN REPEAT GEN_TAC THEN
    x64_mono_tac X64_WRITE_RM_ALL_MONO THEN ASM_REWRITE_TAC[];
    (* XJump *)
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XJumpIf *)
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XCall *)
    x64_mono_tac X64_WRITE_MEM_ALL_MONO THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* XRet *)
    x64_mono_tac X64_READ_MEM_ALL_MONO THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_STEP_ALL_MONO = prove
 (`!exe P Q. (!s. P s ==> Q s) ==> (!s. x64_step_all exe P s ==> x64_step_all exe Q s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[x64_step_all] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:x64_instr#word64` SUBST1_TAC)
    (ISPEC `x64_fetch exe (x64_pc s)` X64_OPTION_CASES) THENL
   [REWRITE_TAC[];
    SPEC_TAC (`p:x64_instr#word64`, `p:x64_instr#word64`) THEN
    MATCH_MP_TAC pair_INDUCT THEN REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    DISCH_THEN (fun h ->
      MATCH_MP_TAC (MATCH_MP (ONCE_REWRITE_RULE[TAUT `(a ==> b ==> c) <=> (b ==> a ==> c)`] X64_INTERP_ALL_MONO) h)) THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* Inductive total-correctness reachability (`Eventually` / Kraken `Ev`) via Knaster-Tarski *)
let x64_ev = new_definition
 `x64_ev exe Q s <=>
    !R. (!t. Q t ==> R t) /\ (!t. x64_step_all exe R t ==> R t) ==> R s`;;

let X64_EV_BASE = prove
 (`!exe Q s. Q s ==> x64_ev exe Q s`,
  REWRITE_TAC[x64_ev] THEN MESON_TAC[]);;

let X64_EV_INDUCT = prove
 (`!exe Q R. (!t. Q t ==> R t) /\ (!t. x64_step_all exe R t ==> R t) ==>
     (!s. x64_ev exe Q s ==> R s)`,
  REWRITE_TAC[x64_ev] THEN MESON_TAC[]);;

let X64_EV_STEP = prove
 (`!exe Q s. x64_step_all exe (x64_ev exe Q) s ==> x64_ev exe Q s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[x64_ev] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  MP_TAC (SPECL [`exe:x64_exec`; `x64_ev exe Q`; `R:x64_state->bool`] X64_STEP_ALL_MONO) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC X64_EV_INDUCT THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let X64_EV_RULES = CONJ X64_EV_BASE X64_EV_STEP;;

let X64_READ_REG64 = prove
 (`!d r k. x64_read_rm_all 8 d (XReg r) k <=> k (x64_regs d r) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_rm_all; BYTES_MODULUS_8] THEN
  SUBGOAL_THEN `U64 (x64_regs d r) MOD WORD64_MOD = U64 (x64_regs d r)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT];
    REWRITE_TAC[W64_U64]]);;

let X64_WRITE_REG64 = prove
 (`!d r v k. x64_write_rm_all 8 d (XReg r) v k <=> k (x64_set_reg d r v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_write_rm_all; BYTES_MODULUS_8] THEN
  SUBGOAL_THEN `U64 v MOD WORD64_MOD = U64 v` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT];
    REWRITE_TAC[W64_U64]]);;

let X64_EV_MOV_RI = prove
 (`!exe Q d pc npc r imm.
     x64_fetch exe pc = SOME (XMov64 (XReg r) (XImm imm), npc) /\
     x64_ev exe Q (MK_x64_state (x64_set_reg d r imm) npc) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; X64_WRITE_REG64]);;

let X64_EV_MOV_RR = prove
 (`!exe Q d pc npc dst src.
     x64_fetch exe pc = SOME (XMov64 (XReg dst) (XRM (XReg src)), npc) /\
     x64_ev exe Q (MK_x64_state (x64_set_reg d dst (x64_regs d src)) npc) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; X64_READ_REG64; X64_WRITE_REG64]);;

let X64_EV_CMP_RR = prove
 (`!exe Q d pc npc r1 r2.
     x64_fetch exe pc = SOME (XCmp (XReg r1) (XRM (XReg r2)), npc) /\
     x64_ev exe Q (MK_x64_state
       (x64_set_flags d (x64_sub_flags (x64_regs d r1) (x64_regs d r2)
          (w64_sub (x64_regs d r1) (x64_regs d r2)))) npc) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; X64_READ_REG64]);;

let X64_EV_BRANCH = prove
 (`!exe Q d pc npc cc tgt.
     x64_fetch exe pc = SOME (XJumpIf cc tgt, npc) /\
     x64_ev exe Q (MK_x64_state d (if x64_test_cond cc (x64_stat d) then x64_labels exe tgt else npc)) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all] THEN
  COND_CASES_TAC THEN
  POP_ASSUM (fun hc -> FIRST_X_ASSUM (ACCEPT_TAC o REWRITE_RULE[hc])));;

let X64_EV_RET = prove
 (`!exe Q d pc npc ra.
     x64_fetch exe pc = SOME (XRet, npc) /\
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME ra /\
     x64_ev exe Q (MK_x64_state (x64_set_reg d RSP (w64_add (x64_regs d RSP) (W64 8))) (W64 ra)) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_read_mem_all]);;

(* Directives, program segments, and Host layout (`X64Layout.v`) *)
let x64_dir_INDUCT, x64_dir_RECURSION = define_type
  "x64_dir = XDirLabel (num list) | XDirInstr x64_instr";;

let x64_host = new_definition
 `x64_host prog (addrOf:num->word64) exe <=>
    (!k lbl. k < LENGTH prog /\ EL k prog = XDirLabel lbl ==>
       x64_labels exe lbl = addrOf k /\ addrOf (SUC k) = addrOf k) /\
    (!k ins. k < LENGTH prog /\ EL k prog = XDirInstr ins ==>
       x64_fetch exe (addrOf k) = SOME (ins, addrOf (SUC k)))`;;

let x64_segment = new_definition
 `x64_segment prog k seg <=>
    k + LENGTH seg <= LENGTH prog /\
    (!i. i < LENGTH seg ==> EL (k + i) prog = EL i seg)`;;

let x64_contains = new_definition
 `x64_contains block prog <=> ?pre post. prog = APPEND pre (APPEND block post)`;;

let EL_APPEND_R = prove
 (`!p q i. EL (LENGTH p + i) (APPEND p q) = EL i q`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; EL; TL]);;

let EL_APPEND_L = prove
 (`!p q i. i < LENGTH p ==> EL i (APPEND p q) = EL i p`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; LT];
    GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[LENGTH; APPEND; LT_SUC; EL; HD; TL]]);;

let X64_CONTAINS_SEGMENT = prove
 (`!(block:A list) (prog:A list). x64_contains block prog ==> ?k. x64_segment prog k block`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_contains; x64_segment] THEN
  STRIP_TAC THEN EXISTS_TAC `LENGTH (pre:A list)` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[ADD_ASSOC; LE_ADD];
    REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND_R] THEN
    MATCH_MP_TAC EL_APPEND_L THEN ASM_REWRITE_TAC[]]);;

let X64_SEG_LABEL = prove
 (`!prog addrOf exe k lbl rest.
     x64_host prog addrOf exe /\ x64_segment prog k (CONS (XDirLabel lbl) rest) ==>
     x64_labels exe lbl = addrOf (SUC k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_host; x64_segment; LENGTH] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`k:num`; `lbl:num list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `k + SUC (LENGTH (rest:x64_dir list))` THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LT_SUC_LE; LE_ADD];
      FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; ADD_CLAUSES; EL; HD]];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let X64_SEG_INSTR = prove
 (`!prog addrOf exe k ins rest.
     x64_host prog addrOf exe /\ x64_segment prog k (CONS (XDirInstr ins) rest) ==>
     x64_fetch exe (addrOf k) = SOME (ins, addrOf (SUC k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_host; x64_segment; LENGTH] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`k:num`; `ins:x64_instr`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `k + SUC (LENGTH (rest:x64_dir list))` THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LT_SUC_LE; LE_ADD];
      FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; ADD_CLAUSES; EL; HD]];
    SIMP_TAC[]]);;

let X64_SEG_TAIL = prove
 (`!prog k d rest. x64_segment prog k (CONS d rest) ==> x64_segment prog (SUC k) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_segment; LENGTH; ADD_CLAUSES] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
  ASM_REWRITE_TAC[LT_SUC; ADD_CLAUSES; EL; TL]);;

(* Concrete ABI blocks from unmodified checker.s (`X64Abi.v`):
   ca_start: movq $6253472382992, %rax; cmpq %rax, %r9; jb ca_drv_decline
   ca_drv_decline: movq $0, %rax; movq $1, %rdx; ret *)
let CA_DRIVER_NEED = new_definition `CA_DRIVER_NEED = 6253472382992`;;
let LBL_CA_START = new_definition `LBL_CA_START = [99;97;95;115;116;97;114;116]`;;
let LBL_CA_DRV_DECLINE = new_definition
  `LBL_CA_DRV_DECLINE = [99;97;95;100;114;118;95;100;101;99;108;105;110;101]`;;

let ca_start_block = new_definition
 `ca_start_block =
   [XDirLabel LBL_CA_START;
    XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)));
    XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
    XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]`;;

let ca_decline_block = new_definition
 `ca_decline_block =
   [XDirLabel LBL_CA_DRV_DECLINE;
    XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)));
    XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)));
    XDirInstr XRet]`;;

let x64_decline_result = new_definition
 `x64_decline_result initial ra s <=>
    x64_pc s = W64 ra /\
    x64_regs (x64_machine s) RAX = W64 0 /\
    x64_regs (x64_machine s) RDX = W64 1 /\
    x64_regs (x64_machine s) RSP = w64_add (x64_regs initial RSP) (W64 8) /\
    x64_dmem (x64_machine s) = x64_dmem initial /\
    (!r. ~(r = RAX) /\ ~(r = RDX) /\ ~(r = RSP) ==>
         x64_regs (x64_machine s) r = x64_regs initial r)`;;

let X64_DRIVER_DECLINES_SMALL_REGION = prove
 (`!prog addrOf exe d ra.
     x64_host prog addrOf exe /\
     x64_contains ca_start_block prog /\
     x64_contains ca_decline_block prog /\
     U64 (x64_regs d R9) < CA_DRIVER_NEED /\
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME ra ==>
     x64_ev exe (x64_decline_result d ra) (MK_x64_state d (x64_labels exe LBL_CA_START))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (MATCH_MP X64_CONTAINS_SEGMENT (ASSUME `x64_contains ca_start_block prog`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `k:num` MP_TAC) THEN
  REWRITE_TAC[ca_start_block] THEN DISCH_TAC THEN
  MP_TAC (MATCH_MP X64_CONTAINS_SEGMENT (ASSUME `x64_contains ca_decline_block prog`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `j:num` MP_TAC) THEN
  REWRITE_TAC[ca_decline_block] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x64_labels exe LBL_CA_START = addrOf (SUC k)` SUBST1_TAC THENL
   [ASM_MESON_TAC[X64_SEG_LABEL]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_labels exe LBL_CA_DRV_DECLINE = addrOf (SUC j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[X64_SEG_LABEL]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC k)
    [XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)));
     XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
     XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]` ASSUME_TAC THENL
   [ASM_MESON_TAC[X64_SEG_TAIL]; ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP X64_SEG_TAIL) THEN DISCH_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP X64_SEG_TAIL) THEN DISCH_TAC THEN
  SUBGOAL_THEN `x64_segment prog (SUC j)
    [XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)));
     XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)));
     XDirInstr XRet]` ASSUME_TAC THENL
   [ASM_MESON_TAC[X64_SEG_TAIL]; ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP X64_SEG_TAIL) THEN DISCH_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP X64_SEG_TAIL) THEN DISCH_TAC THEN
  MATCH_MP_TAC X64_EV_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC k)):word64`; `RAX`; `W64 CA_DRIVER_NEED`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[X64_SEG_INSTR]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_CMP_RR THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC k))):word64`; `R9`; `RAX`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[X64_SEG_INSTR]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC (SUC k)))):word64`; `CB`; `LBL_CA_DRV_DECLINE`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[X64_SEG_INSTR]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CB (x64_stat (x64_set_flags (x64_set_reg d RAX (W64 CA_DRIVER_NEED))
    (x64_sub_flags (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) R9)
                   (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) RAX)
                   (w64_sub (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) R9)
                            (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) RAX)))))`
    (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[x64_test_cond; x64_stat; x64_set_flags; x64_sub_flags; x64_flags_from_result;
                fl_cf; x64_regs; x64_set_reg; put_reg; distinctness "reg16"; W64_SUB_BORROW_IFF;
                U64_W64] THEN
    SUBGOAL_THEN `CA_DRIVER_NEED MOD WORD64_MOD = CA_DRIVER_NEED` SUBST1_TAC THENL
     [REWRITE_TAC[CA_DRIVER_NEED; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_EV_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC j)):word64`; `RAX`; `W64 0`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[X64_SEG_INSTR]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC j))):word64`; `RDX`; `W64 1`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[X64_SEG_INSTR]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_RET THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC (SUC j)))):word64`; `ra:num`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[X64_SEG_INSTR];
    ASM_REWRITE_TAC[x64_dmem; x64_regs; x64_set_reg; x64_set_flags; put_reg; distinctness "reg16"];
    MATCH_MP_TAC (CONJUNCT1 X64_EV_RULES) THEN
    REWRITE_TAC[x64_decline_result; x64_pc; x64_machine; x64_regs; x64_dmem;
                x64_set_reg; x64_set_flags; put_reg; distinctness "reg16"] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let x64_semantics_theorems = [
  "X64_STORE_OUTSIDE", X64_STORE_OUTSIDE;
  "X64_STORE_AT", X64_STORE_AT;
  "X64_LOAD_STORE", X64_LOAD_STORE;
  "X64_LOAD_STORE_WORD", X64_LOAD_STORE_WORD;
  "X64_EV_MOV_RI", X64_EV_MOV_RI;
  "X64_EV_MOV_RR", X64_EV_MOV_RR;
  "X64_EV_CMP_RR", X64_EV_CMP_RR;
  "X64_EV_BRANCH", X64_EV_BRANCH;
  "X64_EV_RET", X64_EV_RET;
  "X64_DRIVER_DECLINES_SMALL_REGION", X64_DRIVER_DECLINES_SMALL_REGION];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed x64_semantics theorem: " ^ name);
    Printf.printf "[X64 SEMANTICS VERIFIED] %s\n%!" name)
    x64_semantics_theorems;;
