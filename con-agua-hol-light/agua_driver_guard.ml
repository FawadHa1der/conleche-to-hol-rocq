(* ========================================================================= *)
(* agua_driver_guard.ml: Faithful HOL Light port of `AguaLAbiDescriptorValues`,*)
(* `AguaLAbiCall.v`, `AguaLTrampolineExit.v`, `AguaLDriverGuard.v`, and      *)
(* `AguaLDriverDecline.v` (`Final/Abi.lean`), bridged end-to-end to the      *)
(* real x86-64 operational semantics (`x64_semantics.ml`), verbatim pinned   *)
(* `checker.s` blocks (`ca_start_block`, `ca_decline_block`), and the ELF    *)
(* exit-code classification (`x64_elf_call.ml`).                             *)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - `X64_EV_MONO`: monotonicity of total-correctness reachability         *)
(*   - `DRIVER_GUARD_MEMORY`, `DRIVER_GUARD_REGISTER`, `DRIVER_GUARD_CALL`:  *)
(*     the initial `MOV RAX, need; CMP R9, RAX; JB label` guard preserves    *)
(*     memory, every non-RAX register, and the complete incoming `abi_call`  *)
(*   - `DRIVER_GUARD_BRANCH`: general unsigned below branch semantics        *)
(*   - `DRIVER_GUARD_FALLTHROUGH`: concrete `ca_start_block` fall-through    *)
(*     when `CA_DRIVER_NEED <= U64 (x64_regs d R9)` preserving `abi_call`    *)
(*   - `DRIVER_DECLINED_RETURN`, `DRIVER_DECLINE_RUN`: concrete decline      *)
(*     return restoring `RSP + 8`, caller return target, memory, and all     *)
(*     six System V callee-saved registers (`RBX, RBP, R12..R15`)            *)
(*   - `DRIVER_DECLINE_EXIT_CODE`, `DRIVER_SMALL_REGION_EXITS_RESOURCE`,     *)
(*     `DRIVER_GUARD_DISPATCH_DICHOTOMY`: full machine-code dichotomy on     *)
(*     `ca_start_block` + `ca_decline_block` bridged to `checker_exit_code`. *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_call;;

(* ------------------------------------------------------------------------- *)
(* Incoming System V ABI state (`AguaLAbiDescriptorValues.v`, `AguaLAbiCall`) *)
(* ------------------------------------------------------------------------- *)
let abi_setup_registers = new_definition
 `abi_setup_registers (rs:reg16->word64) (base:num) (ip:num) (inLen:num) (pp:num) (pinLen:num) <=>
    rs R8  = W64 base /\
    rs RDI = W64 ip /\
    rs RSI = W64 inLen /\
    rs RDX = W64 pp /\
    rs RCX = W64 pinLen`;;

let abi_zero_region = new_definition
 `abi_zero_region (m:word64->byte8 option) (base:num) (size:num) <=>
    !i. i < size ==> m (W64 (base + i)) = SOME (B8 0)`;;

let abi_bytes_loaded = new_definition
 `abi_bytes_loaded (m:word64->byte8 option) (ptr:num) (bs:byte8 list) <=>
    !i. i < LENGTH bs ==> m (W64 (ptr + i)) = SOME (EL i bs)`;;

let abi_owned = new_definition
 `abi_owned (m:word64->byte8 option) (a:word64) <=> ?b. m a = SOME b`;;

let abi_call = new_definition
 `abi_call (base:num) (size:num) (ip:num) (pp:num) (sp:num)
           (input:byte8 list) (pins:byte8 list) (target:word64) (d:x64_data) <=>
    abi_setup_registers (x64_regs d) base ip (LENGTH input) pp (LENGTH pins) /\
    x64_regs d R9 = W64 size /\
    x64_regs d RSP = W64 sp /\
    abi_bytes_loaded (x64_dmem d) ip input /\
    abi_bytes_loaded (x64_dmem d) pp pins /\
    abi_zero_region (x64_dmem d) base size /\
    base + size < WORD64_MOD /\
    ip + LENGTH input < WORD64_MOD /\
    pp + LENGTH pins < WORD64_MOD /\
    (!x. ip <= x /\ x < ip + LENGTH input ==> x < base \/ base + size <= x) /\
    (!x. pp <= x /\ x < pp + LENGTH pins ==> x < base \/ base + size <= x) /\
    (!x. ip <= x /\ x < ip + LENGTH input ==> ~(pp <= x /\ x < pp + LENGTH pins)) /\
    x64_load 8 (x64_dmem d) (W64 sp) = SOME (U64 target) /\
    (!x. sp - 24 <= x /\ x < sp + 8 ==>
         abi_owned (x64_dmem d) (W64 x) /\
         (x < base \/ base + size <= x) /\
         ~(ip <= x /\ x < ip + LENGTH input) /\
         ~(pp <= x /\ x < pp + LENGTH pins)) /\
    24 <= sp /\
    sp + 8 < WORD64_MOD`;;

(* ------------------------------------------------------------------------- *)
(* System V callee-saved preservation & return postcondition                 *)
(* (`AguaLTrampolineExit.v`, `AguaLDriverGuard.v`, `AguaLDriverDecline.v`)   *)
(* ------------------------------------------------------------------------- *)
let driver_guard_code = new_definition
 `driver_guard_code (need:word64) (lbl:num list) =
    [XDirInstr (XMov64 (XReg RAX) (XImm need));
     XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
     XDirInstr (XJumpIf CB lbl)]`;;

let driver_guard_state = new_definition
 `driver_guard_state (need:word64) (d:x64_data) =
    x64_set_flags (x64_set_reg d RAX need)
      (x64_sub_flags (x64_regs d R9) need (w64_sub (x64_regs d R9) need))`;;

let driver_decline_code = new_definition
 `driver_decline_code =
    [XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)));
     XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)));
     XDirInstr XRet]`;;

let driver_declined = new_definition
 `driver_declined (d:x64_data) =
    x64_set_reg (x64_set_reg (x64_set_reg d RAX (W64 0)) RDX (W64 1))
      RSP (w64_add (x64_regs d RSP) (W64 8))`;;

let sysv_callee_saved = new_definition
 `sysv_callee_saved (original:x64_data) (d:x64_data) <=>
    x64_regs d RBX = x64_regs original RBX /\
    x64_regs d RBP = x64_regs original RBP /\
    x64_regs d R12 = x64_regs original R12 /\
    x64_regs d R13 = x64_regs original R13 /\
    x64_regs d R14 = x64_regs original R14 /\
    x64_regs d R15 = x64_regs original R15`;;

let abi_returned_at = new_definition
 `abi_returned_at (sp:num) (original:x64_data) (target:word64) (rax:word64) (rdx:word64) (s:x64_state) <=>
    x64_pc s = target /\
    x64_regs (x64_machine s) RAX = rax /\
    x64_regs (x64_machine s) RDX = rdx /\
    x64_regs (x64_machine s) RSP = W64 (sp + 8) /\
    sysv_callee_saved original (x64_machine s) /\
    x64_dmem (x64_machine s) = x64_dmem original`;;

(* ------------------------------------------------------------------------- *)
(* Helper lemmas: monotonicity of `x64_ev` and 64-bit address + 8            *)
(* ------------------------------------------------------------------------- *)
let X64_EV_MONO = prove
 (`!exe P Q. (!s. P s ==> Q s) ==> (!s. x64_ev exe P s ==> x64_ev exe Q s)`,
  REWRITE_TAC[x64_ev] THEN MESON_TAC[]);;

let W64_ADD_8 = prove
 (`!sp. sp + 8 < WORD64_MOD ==> w64_add (W64 sp) (W64 8) = W64 (sp + 8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_add; U64_W64] THEN
  SUBGOAL_THEN `sp MOD WORD64_MOD = sp` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 8` THEN
    ASM_REWRITE_TAC[LE_ADD];
    SUBGOAL_THEN `8 MOD WORD64_MOD = 8` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      REFL_TAC]]);;

let CA_DRIVER_NEED_LT_MOD = prove
 (`CA_DRIVER_NEED < WORD64_MOD`,
  REWRITE_TAC[CA_DRIVER_NEED; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let U64_CA_DRIVER_NEED = prove
 (`U64 (W64 CA_DRIVER_NEED) = CA_DRIVER_NEED`,
  REWRITE_TAC[U64_W64] THEN MATCH_MP_TAC MOD_LT THEN ACCEPT_TAC CA_DRIVER_NEED_LT_MOD);;

(* ------------------------------------------------------------------------- *)
(* Guard preservation theorems (`AguaLDriverGuard.v`)                        *)
(* ------------------------------------------------------------------------- *)
let DRIVER_GUARD_MEMORY = prove
 (`!need d. x64_dmem (driver_guard_state need d) = x64_dmem d`,
  REWRITE_TAC[driver_guard_state; x64_dmem; x64_set_flags; x64_set_reg]);;

let DRIVER_GUARD_REGISTER = prove
 (`!need d r. ~(r = RAX) ==> x64_regs (driver_guard_state need d) r = x64_regs d r`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[driver_guard_state; x64_regs; x64_set_flags; x64_set_reg; put_reg]);;

let DRIVER_GUARD_CALL = prove
 (`!need base size ip pp sp input pins target d.
     abi_call base size ip pp sp input pins target d ==>
     abi_call base size ip pp sp input pins target (driver_guard_state need d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abi_call; abi_setup_registers; DRIVER_GUARD_MEMORY;
              driver_guard_state; x64_regs; x64_set_flags; x64_set_reg;
              put_reg; distinctness "reg16"] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let DRIVER_GUARD_BRANCH = prove
 (`!prog addrOf exe k need lbl d Q.
     x64_host prog addrOf exe /\
     x64_segment prog k (driver_guard_code need lbl) /\
     x64_ev exe Q
       (MK_x64_state (driver_guard_state need d)
         (if U64 (x64_regs d R9) < U64 need then x64_labels exe lbl
          else addrOf (SUC (SUC (SUC k))))) ==>
     x64_ev exe Q (MK_x64_state d (addrOf k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[driver_guard_code] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x64_segment prog (SUC k)
    [XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
     XDirInstr (XJumpIf CB lbl)]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XMov64 (XReg RAX) (XImm need))` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC (SUC k)) [XDirInstr (XJumpIf CB lbl)]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)))` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC k):word64`; `RAX`; `need:word64`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC
      [`prog:x64_dir list`;
       `[XDirInstr (XCmp (XReg R9) (XRM (XReg RAX))); XDirInstr (XJumpIf CB lbl)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_CMP_RR THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC k)):word64`; `R9`; `RAX`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[XDirInstr (XJumpIf CB lbl)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC k))):word64`; `CB`; `lbl:num list`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_set_flags (x64_set_reg d RAX need)
       (x64_sub_flags (x64_regs (x64_set_reg d RAX need) R9)
                      (x64_regs (x64_set_reg d RAX need) RAX)
                      (w64_sub (x64_regs (x64_set_reg d RAX need) R9)
                               (x64_regs (x64_set_reg d RAX need) RAX))) =
     driver_guard_state need d` SUBST1_TAC THENL
   [REWRITE_TAC[driver_guard_state; x64_regs; x64_set_reg; put_reg; distinctness "reg16"];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_test_cond CB (x64_stat (driver_guard_state need d)) <=>
     U64 (x64_regs d R9) < U64 need` SUBST1_TAC THENL
   [REWRITE_TAC[driver_guard_state; x64_test_cond; x64_stat; x64_set_flags;
                x64_sub_flags; x64_flags_from_result; fl_cf; W64_SUB_BORROW_IFF];
    FIRST_ASSUM ACCEPT_TAC]);;

let DRIVER_GUARD_FALLTHROUGH = prove
 (`!prog addrOf exe k base size ip pp sp input pins target d.
     x64_host prog addrOf exe /\
     x64_segment prog k ca_start_block /\
     abi_call base size ip pp sp input pins target d /\
     CA_DRIVER_NEED <= size ==>
     x64_ev exe
       (\s. x64_pc s = addrOf (SUC (SUC (SUC (SUC k)))) /\
            x64_machine s = driver_guard_state (W64 CA_DRIVER_NEED) d /\
            abi_call base size ip pp sp input pins target (x64_machine s))
       (MK_x64_state d (x64_labels exe LBL_CA_START))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ca_start_block] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x64_labels exe LBL_CA_START = addrOf (SUC k)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_SEG_LABEL THEN
    MAP_EVERY EXISTS_TAC
      [`prog:x64_dir list`;
       `[XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)));
         XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
         XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC DRIVER_GUARD_BRANCH THEN
  MAP_EVERY EXISTS_TAC
    [`prog:x64_dir list`; `W64 CA_DRIVER_NEED`; `LBL_CA_DRV_DECLINE`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[driver_guard_code] THEN MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirLabel LBL_CA_START` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(U64 (x64_regs d R9) < U64 (W64 CA_DRIVER_NEED))`
    (fun h -> REWRITE_TAC[h]) THENL
   [MP_TAC (ASSUME `abi_call base size ip pp sp input pins target d`) THEN
    REWRITE_TAC[abi_call] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[U64_CA_DRIVER_NEED; U64_W64; NOT_LT] THEN
    SUBGOAL_THEN `size MOD WORD64_MOD = size` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `base + size` THEN
      ASM_REWRITE_TAC[LE_ADDR];
      FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC (CONJUNCT1 X64_EV_RULES) THEN
    REWRITE_TAC[x64_pc; x64_machine] THEN
    MATCH_MP_TAC DRIVER_GUARD_CALL THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Decline return & exit-code bridge (`AguaLDriverDecline.v`, `X64Abi.v`)    *)
(* ------------------------------------------------------------------------- *)
let DRIVER_DECLINED_RETURN = prove
 (`!sp original need.
     x64_regs original RSP = W64 sp /\ sp + 8 < WORD64_MOD ==>
     x64_regs (driver_declined (driver_guard_state need original)) RAX = W64 0 /\
     x64_regs (driver_declined (driver_guard_state need original)) RDX = W64 1 /\
     x64_regs (driver_declined (driver_guard_state need original)) RSP = W64 (sp + 8) /\
     sysv_callee_saved original (driver_declined (driver_guard_state need original)) /\
     x64_dmem (driver_declined (driver_guard_state need original)) = x64_dmem original`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[driver_declined; driver_guard_state; sysv_callee_saved;
              x64_regs; x64_dmem; x64_set_reg; x64_set_flags;
              put_reg; distinctness "reg16"] THEN
  ASM_SIMP_TAC[W64_ADD_8]);;

let DRIVER_DECLINE_RUN = prove
 (`!prog addrOf exe k need base size ip pp sp input pins target original.
     x64_host prog addrOf exe /\
     x64_segment prog k driver_decline_code /\
     abi_call base size ip pp sp input pins target original ==>
     x64_ev exe (abi_returned_at sp original target (W64 0) (W64 1))
       (MK_x64_state (driver_guard_state need original) (addrOf k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[driver_decline_code] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x64_segment prog (SUC k)
    [XDirInstr (XMov64 (XReg RDX) (XImm (W64 1))); XDirInstr XRet]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)))` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC (SUC k)) [XDirInstr XRet]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)))` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC k):word64`; `RAX`; `W64 0`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC
      [`prog:x64_dir list`;
       `[XDirInstr (XMov64 (XReg RDX) (XImm (W64 1))); XDirInstr XRet]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC k)):word64`; `RDX`; `W64 1`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[XDirInstr XRet]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC (ASSUME `abi_call base size ip pp sp input pins target original`) THEN
  REWRITE_TAC[abi_call] THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_EV_RET THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC k))):word64`; `U64 target`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[driver_guard_state; x64_dmem; x64_regs; x64_set_reg;
                    x64_set_flags; put_reg; distinctness "reg16"];
    MATCH_MP_TAC (CONJUNCT1 X64_EV_RULES) THEN
    REWRITE_TAC[abi_returned_at; W64_U64; x64_pc; x64_machine] THEN
    MP_TAC (SPECL [`sp:num`; `original:x64_data`; `need:word64`] DRIVER_DECLINED_RETURN) THEN
    ASM_REWRITE_TAC[driver_declined; driver_guard_state; x64_regs; x64_set_reg;
                    x64_set_flags; put_reg; distinctness "reg16"]]);;

let DRIVER_DECLINE_EXIT_CODE = prove
 (`!initial ra s.
     x64_decline_result initial ra s ==>
     checker_exit_code (x64_machine s) = 3 /\
     sysv_callee_saved initial (x64_machine s) /\
     x64_dmem (x64_machine s) = x64_dmem initial`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decline_result; sysv_callee_saved] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EXIT_RESOURCE] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[distinctness "reg16"]);;

let DRIVER_SMALL_REGION_EXITS_RESOURCE = prove
 (`!prog addrOf exe base size ip pp sp input pins target d.
     x64_host prog addrOf exe /\
     x64_contains ca_start_block prog /\
     x64_contains ca_decline_block prog /\
     abi_call base size ip pp sp input pins target d /\
     size < CA_DRIVER_NEED ==>
     x64_ev exe
       (\s. abi_returned_at sp d target (W64 0) (W64 1) s /\
            checker_exit_code (x64_machine s) = 3)
       (MK_x64_state d (x64_labels exe LBL_CA_START))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ASSUME `abi_call base size ip pp sp input pins target d`) THEN
  REWRITE_TAC[abi_call] THEN STRIP_TAC THEN
  MP_TAC (SPECL
    [`exe:x64_exec`;
     `x64_decline_result d (U64 target)`;
     `\s. abi_returned_at sp d target (W64 0) (W64 1) s /\
          checker_exit_code (x64_machine s) = 3`]
    X64_EV_MONO) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC (SPECL [`d:x64_data`; `U64 target`; `s:x64_state`] DRIVER_DECLINE_EXIT_CODE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC (ASSUME `x64_decline_result d (U64 target) s`) THEN
    REWRITE_TAC[x64_decline_result] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[abi_returned_at; W64_U64; W64_ADD_8];
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC X64_DRIVER_DECLINES_SMALL_REGION THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `addrOf:num->word64`] THEN
    ASM_REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `size MOD WORD64_MOD = size` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `base + size` THEN
      ASM_REWRITE_TAC[LE_ADDR];
      FIRST_ASSUM ACCEPT_TAC]]);;

let DRIVER_GUARD_DISPATCH_DICHOTOMY = prove
 (`!prog addrOf exe k base size ip pp sp input pins target d.
     x64_host prog addrOf exe /\
     x64_segment prog k ca_start_block /\
     x64_contains ca_start_block prog /\
     x64_contains ca_decline_block prog /\
     abi_call base size ip pp sp input pins target d ==>
     (size < CA_DRIVER_NEED /\
      x64_ev exe
        (\s. abi_returned_at sp d target (W64 0) (W64 1) s /\
             checker_exit_code (x64_machine s) = 3)
        (MK_x64_state d (x64_labels exe LBL_CA_START))) \/
     (CA_DRIVER_NEED <= size /\
      x64_ev exe
        (\s. x64_pc s = addrOf (SUC (SUC (SUC (SUC k)))) /\
             x64_machine s = driver_guard_state (W64 CA_DRIVER_NEED) d /\
             abi_call base size ip pp sp input pins target (x64_machine s))
        (MK_x64_state d (x64_labels exe LBL_CA_START)))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `size < CA_DRIVER_NEED` THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC DRIVER_SMALL_REGION_EXITS_RESOURCE THEN
      MAP_EVERY EXISTS_TAC
        [`prog:x64_dir list`; `addrOf:num->word64`; `base:num`; `size:num`;
         `ip:num`; `pp:num`; `input:byte8 list`; `pins:byte8 list`] THEN
      ASM_REWRITE_TAC[]];
    DISJ2_TAC THEN
    SUBGOAL_THEN `CA_DRIVER_NEED <= size` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC DRIVER_GUARD_FALLTHROUGH THEN
      MAP_EVERY EXISTS_TAC [`prog:x64_dir list`] THEN
      ASM_REWRITE_TAC[]]]);;

let agua_driver_guard_theorems = [
  "X64_EV_MONO", X64_EV_MONO;
  "W64_ADD_8", W64_ADD_8;
  "DRIVER_GUARD_MEMORY", DRIVER_GUARD_MEMORY;
  "DRIVER_GUARD_REGISTER", DRIVER_GUARD_REGISTER;
  "DRIVER_GUARD_CALL", DRIVER_GUARD_CALL;
  "DRIVER_GUARD_BRANCH", DRIVER_GUARD_BRANCH;
  "DRIVER_GUARD_FALLTHROUGH", DRIVER_GUARD_FALLTHROUGH;
  "DRIVER_DECLINED_RETURN", DRIVER_DECLINED_RETURN;
  "DRIVER_DECLINE_RUN", DRIVER_DECLINE_RUN;
  "DRIVER_DECLINE_EXIT_CODE", DRIVER_DECLINE_EXIT_CODE;
  "DRIVER_SMALL_REGION_EXITS_RESOURCE", DRIVER_SMALL_REGION_EXITS_RESOURCE;
  "DRIVER_GUARD_DISPATCH_DICHOTOMY", DRIVER_GUARD_DISPATCH_DICHOTOMY;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed ConAgua driver guard theorem: " ^ name);
    Printf.printf "[AGUA DRIVER GUARD VERIFIED] %s\n%!" name
  ) agua_driver_guard_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_driver_guard";;
