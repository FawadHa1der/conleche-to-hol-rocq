(* ========================================================================= *)
(* tests.ml: Executable Test Suite for the HOL Light Port of ConAgua         *)
(*                                                                           *)
(* Proves concrete examples of the existing abstract model:                 *)
(*   1. Arena Handle packing/unpacking (`pack_handle`, `idxE`, `tierE`)      *)
(*   2. Tiered array addressing (`tierA`, `tier1`, `tiers`)                  *)
(*   3. Short-circuit condition evaluation (`LAnd` OOB guard safety)         *)
(*   4. Abstract instruction execution (`Ev (checkerFile_code 1000)`)       *)
(*      input buffer reaching `pc = 2000` with `rdx = 0 /\ rax = ACCEPT_WORD`*)
(*   5. End-to-end `False` rejection on multi-step x64 `checkerFile`         *)
(*   6. Single-expression runtime LCF kernel assertion (`axioms () = 3`)     *)
(* ========================================================================= *)

(* 1. Arena Handle Bit-Packing & Unpacking Test *)
let TEST_HANDLE_ROUNDTRIP = prove
 (`idxE (pack_handle (MK_handle 5 1 42)) = 42 /\
   tierE (pack_handle (MK_handle 5 1 42)) = 1 /\
   tagE (pack_handle (MK_handle 5 1 42)) = 5`,
  REWRITE_TAC[pack_handle; idxE; tierE; tagE] THEN CONV_TAC NUM_REDUCE_CONV);;

(* 2. Tiered Array Indexing Test (`A<t>[i]`) *)
let TEST_TIERA_INDEXING = prove
 (`tierA 10 0 = 10 /\
   tierA 10 1 = 266 /\
   tierA 10 2 = 10 /\
   tierA 10 3 = 266`,
  REWRITE_TAC[tierA; tier1] THEN CONV_TAC NUM_REDUCE_CONV);;

(* 3. Short-Circuit Guard Evaluation Test (`i < len && b[i] == c` OOB safety)*)
let sampleEmptyLMem = new_definition
  `sampleEmptyLMem =
     MK_lmem (\b. []) (\w. []) (\g. 0) NONE`;;

let TEST_LCOND_SHORT_CIRCUIT = prove
 (`leval_cond sampleEmptyLMem (\x. 5)
     (LAnd (LCmpLt (LLocal 0) (LConst 0))
           (LCmpEq (LReadByte 0 (LLocal 0)) (LConst 65))) = INR F`,
  REWRITE_TAC[leval_cond; leval_expr; lsum_bind] THEN CONV_TAC NUM_REDUCE_CONV);;

(* 4. Positive Non-Vacuity Witness: Valid Input Accepted by Multi-Step x64   *)
(* An empty NDJSON byte buffer `[]` with sufficient region size `MIN_REGION` *)
(* steps instruction-by-instruction from `abiStartL 1000` (`pc = 1000` ->    *)
(* `1001` -> `1002` -> `1010` -> `1011` -> `2000`) with `rdx = 0`,           *)
(* `rax = ACCEPT_WORD` (`0x414343455054`), and `RegsRestored`.               *)
let sampleValidLMem = new_definition
  `sampleValidLMem =
     MK_lmem (\b. []) (\w. []) (\g. 0) NONE`;;

let sampleValidRegs = new_definition
  `sampleValidRegs =
     MK_x64_regs 0 0 MIN_REGION_BYTES 0 4096 4096 11 12 13 14 15`;;

let sampleValidMachine = new_definition
  `sampleValidMachine =
     MK_x64_state (abiStartL 1000) sampleValidRegs sampleValidRegs sampleValidLMem 2000`;;

let TEST_ABICALL_VALID = prove
 (`AbiCall 1000 [] [] sampleValidMachine 2000`,
  REWRITE_TAC[AbiCall; sampleValidMachine; sampleValidLMem;
              x64_pc; x64_ret_addr; x64_lmem; lm_bytes; abiStartL]);;

let SCANLINE_EMPTY = prove
 (`scanLine [] = INR LRBlank`,
  REWRITE_TAC[scanLine; tpl_in; tpl_ie; tpl_thmAll;
              stripPrefixNat; stripPrefix; stripPrefix_head; is_some]);;

let PARSECHUNKS_EMPTY_BUFFER = prove
 (`parseChunks [[]] = INR []`,
  REWRITE_TAC[parseChunks; concatBytes; APPEND; splitLines; splitLines_go;
              parseLines; SCANLINE_EMPTY; applyLine; sum_bind;
              STATED_INIT; st_decls]);;

let TEST_VALID_DRIVER_ACCEPTS = prove
 (`?m'. drv_outcome MAX_FUEL_62 MAX_FUEL_62 sampleValidLMem = OutOk ACCEPT_WORD m'`,
  REWRITE_TAC[drv_outcome; drv_step2; lrun_entry1; lrun_entry2_all;
              lexec; checkAL_stmt; checkBL_all_stmt; lexec_stmt;
              MAX_FUEL_62_NZ; NOT_ADD_LT_HIGH_BIT_63; sampleValidLMem; lm_bytes;
              twinPhaseA; twinPhaseB; DECODEPINS_VERIFIED;
              PARSECHUNKS_EMPTY_BUFFER; preparePrelude;
              builtinPreludeDecls; APPEND;
              installAll; installDeclStep; installDeclBody; installBasisKind;
              checkPendingList; checkPending; checkDecl; checkDeclBody;
              checkBasisKind; verifiedChecks;
              ENV_EMPTY; ENV_FIND; find_const; env_consts; env_tables; is_some;
              ci_name; toConstantVal; cv_name; falseCI; emptyCI; natCI; quotCI; eqCI;
              q_installedEnv; q_indEnv; q_liftEnv; q_mkEnv; q_formerEnv;
              q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw;
              e_installedEnv; e_reflEnv; e_eqEnv; e_recRaw; e_reflRaw;
              z_falseInstalled; z_emptyInstalled; z_falseEnv; z_emptyEnv; z_falseRec; z_emptyRec; z_recRaw;
              n_installedEnv; n_succEnv; n_zeroEnv; n_natEnv; n_add;
              n_natRaw; n_zeroRaw; n_succRaw; n_recRaw;
              eqReflName; eqRecName; eqName; falseName; emptyName; falseRecName; emptyRecName;
              natName; natZeroName; natSuccName; natRecName;
              quotMkName; quotLiftName; quotIndName; quotSoundName; quotName;
              injectivity "kname"; injectivity "list"; distinctness "list"; distinctness "kname";
              injectivity "sum"; distinctness "sum";
              injectivity "option"; distinctness "option";
              ARITH_EQ; sum_bind; FST; SND;
              entry1_res_to_outcome; entry2_all_frozen_to_outcome;
              phase_b_res_to_outcome; opt_err_to_sum;
              tpa_pins; tpa_env; tpa_pending; lmem_set_global; lmem_set_frozen;
              lm_frozen; LE_ADD; drv_step2; injectivity "loutcome"] THEN
  MESON_TAC[]);;

let TEST_X64_VALID_ACCEPTS = prove
 (`Ev (checkerFile_code 1000)
     (\st. x64_pc st = 2000 /\
           RegsRestored (x64_regs_of sampleValidMachine) (x64_regs_of st) /\
           reg_rdx (x64_regs_of st) = 0 /\
           reg_rax (x64_regs_of st) = ACCEPT_WORD)
     sampleValidMachine`,
  MP_TAC TEST_VALID_DRIVER_ACCEPTS THEN STRIP_TAC THEN
  MATCH_MP_TAC EV_MONO THEN
  EXISTS_TAC
    `\st. x64_pc st = x64_ret_addr sampleValidMachine /\
          RegsRestored (x64_regs_of sampleValidMachine) (x64_regs_of st) /\
          (if Layout_Ok (reg_rdi (x64_regs_of sampleValidMachine))
                        (LENGTH (lm_bytes (x64_lmem sampleValidMachine) IN_BUF_ARR))
                        (LENGTH (lm_bytes (x64_lmem sampleValidMachine) PIN_BUF_ARR))
           then OutcomeRel (x64_lmem sampleValidMachine)
                  (drv_outcome MAX_FUEL_62 MAX_FUEL_62 (x64_lmem sampleValidMachine)) st
           else OutcomeRel (x64_lmem sampleValidMachine) OutExhausted st)` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC COMPILE_CORRECT THEN
   EXISTS_TAC `1000` THEN
   REWRITE_TAC[CODE_CHECKERFILE_CANONICAL; sampleValidMachine; x64_pc];
   GEN_TAC THEN BETA_TAC THEN
   REWRITE_TAC[sampleValidMachine; x64_ret_addr; x64_regs_of; x64_lmem] THEN
   ASM_REWRITE_TAC[sampleValidRegs; sampleValidLMem;
                   reg_rdi; lm_bytes; LENGTH; Layout_Ok; MIN_REGION_BYTES;
                   HIGH_BIT_63; LE_REFL; OutcomeRel;
                   rdx_of_loutcome; rax_of_loutcome] THEN
   CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]]);;

(* 5. End-to-End `False` Export Buffer Rejection at Multi-Step x64 Level     *)
let sampleFalseLMem = new_definition
  `sampleFalseLMem =
     MK_lmem (\b. if b = IN_BUF_ARR then falseExportBuffer else [])
             (\w. []) (\g. 0) NONE`;;

let sampleFalseMachine = new_definition
  `sampleFalseMachine =
     MK_x64_state (abiStartL 1000) sampleValidRegs sampleValidRegs sampleFalseLMem 2000`;;

let TEST_X64_FALSE_REJECTED = prove
 (`!S. SetTheory S
       ==> Ev (checkerFile_code 1000)
             (\st. x64_pc st = 2000 /\
                   RegsRestored (x64_regs_of sampleFalseMachine) (x64_regs_of st) /\
                   ~(reg_rdx (x64_regs_of st) = 0 /\
                     reg_rax (x64_regs_of st) = ACCEPT_WORD))
             sampleFalseMachine`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CHECKERFILE_NO_FALSE THEN
  MAP_EVERY EXISTS_TAC [`S:st_ops`; `1000`; `falseExportBuffer`; `[]:num list`; `64`] THEN
  ASM_REWRITE_TAC[CODE_CHECKERFILE_CANONICAL; PLATFORM_64BIT;
                  JSONWITHTHEOREMFALSE_FALSEEXPORTBUFFER;
                  AbiCall; sampleFalseMachine; sampleFalseLMem;
                  x64_pc; x64_ret_addr; x64_lmem; lm_bytes;
                  IN_BUF_ARR; PIN_BUF_ARR; abiStartL; SMALL_NUM_NE]);;

(* 6. Single-Expression Runtime LCF Kernel Assertion for ConAgua             *)
let () =
  assert (
    List.length (axioms ()) = 3 &&
    hyp CHECKERFILE_ACCEPTS = [] &&
    concl CHECKERFILE_ACCEPTS =
      `!code k0 b pb bits dm ra.
         Code_checkerFile code k0 /\
         Platform_64bit bits /\
         AbiCall k0 b pb dm ra
         ==> Ev code
               (\st. x64_pc st = ra /\
                     (reg_rdx (x64_regs_of st) = 0 /\
                      reg_rax (x64_regs_of st) = ACCEPT_WORD
                      ==> TwinAccepts [b]) /\
                     (reg_rdx (x64_regs_of st) = 2 /\
                      ~(err_class_of_code (reg_rax (x64_regs_of st)) = 0)
                      ==> TwinVerdict [b] (err_class_of_code (reg_rax (x64_regs_of st)))))
               dm` &&
    hyp CHECKERFILE_MODEL_EXISTS = [] &&
    concl CHECKERFILE_MODEL_EXISTS =
      `!S code k0 b pb bits dm ra.
         SetTheory S /\
         Code_checkerFile code k0 /\
         Platform_64bit bits /\
         AbiCall k0 b pb dm ra
         ==> Ev code
               (\st. x64_pc st = ra /\
                     RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
                     (reg_rdx (x64_regs_of st) = 0 /\
                      reg_rax (x64_regs_of st) = ACCEPT_WORD
                      ==> ?pins ds all env.
                            parseChunks [b] = INR ds /\
                            preparePrelude builtinPreludeDecls ds = INR all /\
                            checkDecls ModeVerified pins all = INR env /\
                            checkDeclsPure ModeVerified pins all = INR env /\
                            Model S env))
               dm` &&
    hyp CHECKERFILE_NO_FALSE = [] &&
    concl CHECKERFILE_NO_FALSE =
      `!S code k0 b pb bits dm ra.
         SetTheory S /\
         Code_checkerFile code k0 /\
         Platform_64bit bits /\
         AbiCall k0 b pb dm ra /\
         jsonWithTheoremFalse [b]
         ==> Ev code
               (\st. x64_pc st = ra /\
                     RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
                     ~(reg_rdx (x64_regs_of st) = 0 /\
                       reg_rax (x64_regs_of st) = ACCEPT_WORD))
               dm` &&
    hyp CHECKERFILE_THREADS_NO_FALSE = [] &&
    concl CHECKERFILE_THREADS_NO_FALSE =
      `!S code k0 b pb bits dm1 ra1 st1 k.
         SetTheory S /\
         Code_checkerFile code k0 /\
         Platform_64bit bits /\
         jsonWithTheoremFalse [b]
         ==> ~(ThreadsRun k0 b pb dm1 ra1 st1 k)`
  );;

let () =
  Printf.printf "\n==================================================================\n";
  Printf.printf "ConAgua HOL Light Executable Test Suite Complete\n";
  Printf.printf "Runtime LCF Kernel Assertion: PASSED (3 standard axioms, 0 hypotheses)\n";
  List.iter (fun (name, th) ->
    Printf.printf "\n[TEST PASSED] %s:\n  %s\n" name (string_of_thm th))
    [("TEST_HANDLE_ROUNDTRIP", TEST_HANDLE_ROUNDTRIP);
     ("TEST_TIERA_INDEXING", TEST_TIERA_INDEXING);
     ("TEST_LCOND_SHORT_CIRCUIT", TEST_LCOND_SHORT_CIRCUIT);
     ("TEST_ABICALL_VALID", TEST_ABICALL_VALID);
     ("TEST_VALID_DRIVER_ACCEPTS", TEST_VALID_DRIVER_ACCEPTS);
     ("TEST_X64_VALID_ACCEPTS", TEST_X64_VALID_ACCEPTS);
     ("TEST_X64_FALSE_REJECTED", TEST_X64_FALSE_REJECTED)];
  Printf.printf "==================================================================\n%!";;
