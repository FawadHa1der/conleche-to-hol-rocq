(* WF clauses remain valid under graded environment growth, with the exact
   source pin guard and the actual stored operation retained. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Source_native;;
open Source_literal_sound;;
open Source_nat_pins;;
open Source_nat_context;;
open Source_nat_growth;;
open Source_nat_invariant;;
open Source_nat_wf_checks;;
open Source_nat_wf_install_facts;;
open Source_nat_wf_statement_typing;;
open Source_nat_wf_holds;;
let SOURCE_WF_CERTIFIED = new_definition
 `source_wfCertified S cval env <=> !phi c. MEM c source_natWfNames /\ source_natOpStored env c ==>
   source_divModEnvGuard env c /\ ALL(source_wfHolds S cval env phi)(source_divModCertStmts c)`;;
let () = Printf.printf "[WF INVARIANT] CERTIFIED_EMPTY\n%!";;
let SOURCE_WF_CERTIFIED_EMPTY = prove
 (`!S cval. source_wfCertified S cval Env_empty`,
  REWRITE_TAC[SOURCE_WF_CERTIFIED; SOURCE_NAT_OP_STORED; ENV_EMPTY; ENV_FIND; env_consts; find_const]);;
let () = Printf.printf "[WF INVARIANT] GUARD_GROWTH\n%!";;
let SOURCE_WF_GUARD_GROWTH = prove
 (`!env out c. source_lookupGrowth env out /\ source_divModEnvGuard env c ==> source_divModEnvGuard out c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_ENV_GUARD] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_NAT_GUARD_GROWTH; SOURCE_NAT_DEPENDENCIES_GROWTH; SOURCE_OPT_GUARD_GROWTH; SOURCE_LOOKUP_GROWTH]);;
let () = Printf.printf "[WF INVARIANT] HOLDS_GROWTH\n%!";;
let SOURCE_WF_HOLDS_GROWTH = prove
 (`!S cval env cval' env' phi c st. SetTheory S /\ GradedEnvModel S env cval /\ GradedTransfer S cval env cval' env' /\
   MEM c source_natWfNames /\ source_divModEnvGuard env c /\ MEM st(source_divModCertStmts c) /\ source_wfHolds S cval env phi st ==>
   source_wfHolds S cval' env' phi st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_WF_HOLDS] THEN X_GEN_TAC `rho:num->V` THEN STRIP_TAC THEN
  SUBGOAL_THEN `GSat S cval env source_natEquationContext phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAT_CONTEXT_GROWTH_BACK THEN MAP_EVERY EXISTS_TAC [`cval':kname->(kname->num)->V`;`env':kenv`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_WF_ENV_GUARD; SOURCE_NAT_GUARD; SOURCE_NAT_GUARD_LITERAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\h. GInferSem S cval env source_natEquationContext(source_readAt 2 h)(ESort LZero))(FST(st:kexpr list#kexpr)) /\
    GInferSem S cval env source_natEquationContext(source_readAt 2(SND(st:kexpr list#kexpr)))(ESort LZero)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_natEquationContext`;`2`;`c:kname`] SOURCE_WF_STATEMENTS_TYPED) THEN
    ASM_REWRITE_TAC[SOURCE_WF_CONTEXT_SLOTS; GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `st:kexpr list#kexpr`) THEN
    ASM_REWRITE_TAC[ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\h. interp S cval' env'(source_readAt 2 h)phi rho=interp S cval env(source_readAt 2 h)phi rho)(FST(st:kexpr list#kexpr))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `h:kexpr` THEN DISCH_TAC THEN
    SUBGOAL_THEN `GInferSem S cval env source_natEquationContext(source_readAt 2 h)(ESort LZero)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GSYM ALL_MEM]; ALL_TAC] THEN
    SUBGOAL_THEN `GradedDenoted S cval env(source_readAt 2 h)phi rho` ASSUME_TAC THENL
     [ASM_MESON_TAC[GINFER_AT]; ASM_MESON_TAC[GradedTransfer]]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\h. ?w. st_mem S w(interp S cval env(source_readAt 2 h)phi rho))(FST(st:kexpr list#kexpr))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[GSYM ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `?w. st_mem S w(interp S cval env(source_readAt 2(SND(st:kexpr list#kexpr)))phi rho)` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_HOLDS];
    SUBGOAL_THEN `GradedDenoted S cval env(source_readAt 2(SND(st:kexpr list#kexpr)))phi rho` ASSUME_TAC THENL
     [ASM_MESON_TAC[GINFER_AT]; ASM_MESON_TAC[GradedTransfer]]]);;
let () = Printf.printf "[WF INVARIANT] CERTIFIED_CONSERVATIVE\n%!";;
let SOURCE_WF_CERTIFIED_CONSERVATIVE = prove
 (`!S cval env cval' env'. SetTheory S /\ GradedEnvModel S env cval /\ GradedTransfer S cval env cval' env' /\
   source_lookupGrowth env env' /\ (!c. MEM c source_natWfNames /\ source_natOpStored env' c ==> source_natOpStored env c) /\
   source_wfCertified S cval env ==> source_wfCertified S cval' env'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_CERTIFIED] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_divModEnvGuard env c /\ ALL(source_wfHolds S cval env phi)(source_divModCertStmts c)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_GUARD_GROWTH];
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_WF_HOLDS_GROWTH; GSYM ALL_MEM]]);;
let () = Printf.printf "[WF INVARIANT] CERTIFIED_PINS\n%!";;
let SOURCE_WF_CERTIFIED_PINS = prove
 (`!S cval env c. source_wfCertified S cval env /\ MEM c source_natWfNames /\ source_natOpStored env c ==>
   source_natOpGuard env c /\ source_natOpStoredOk env c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_divModEnvGuard env c` ASSUME_TAC THENL
   [MP_TAC(SPECL [`\n:kname. 0`;`c:kname`] (REWRITE_RULE[SOURCE_WF_CERTIFIED](ASSUME `source_wfCertified S cval env`))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_MESON_TAC[SOURCE_WF_ENV_GUARD; SOURCE_NAT_OP_DEPS_SELF; GSYM ALL_MEM]]);;
let source_nat_wf_invariant_theorems = [
 "SOURCE_WF_CERTIFIED_EMPTY",SOURCE_WF_CERTIFIED_EMPTY;
 "SOURCE_WF_GUARD_GROWTH",SOURCE_WF_GUARD_GROWTH;
 "SOURCE_WF_HOLDS_GROWTH",SOURCE_WF_HOLDS_GROWTH;
 "SOURCE_WF_CERTIFIED_CONSERVATIVE",SOURCE_WF_CERTIFIED_CONSERVATIVE;
 "SOURCE_WF_CERTIFIED_PINS",SOURCE_WF_CERTIFIED_PINS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF INVARIANT VERIFIED] %s\n%!" name) source_nat_wf_invariant_theorems;;
