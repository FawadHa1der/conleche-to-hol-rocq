(* Semantic typing rules used by every source structural recurrence. *)
open Con_leche;;
open Graded_kernel;;
open Source_literal_sound;;
open Source_nat_context;;
let SOURCE_NAT_TERM_CONSTANT = prove
 (`!S cval env Gamma c t. GradedEnvModel S env cval /\ source_monoDecl env c (EConst t []) ==>
   GInferSem S cval env Gamma (EConst c [])(EConst t [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; MAP]);;
let SOURCE_NAT_TERM_UNARY = prove
 (`!S cval env Gamma c a t. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env c (EForall(EConst natName [])(EConst t [])) /\ GInferSem S cval env Gamma a (EConst natName []) ==>
   GInferSem S cval env Gamma (EApp(EConst c [])a)(EConst t [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma (EConst c [])(EForall(EConst natName [])(EConst t []))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; MAP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;`EConst c []`;`a:kexpr`;
    `EConst natName []`;`EConst t []`] SOURCE_GINFER_APPLY) THEN ASM_REWRITE_TAC[inst0; inst]);;
let SOURCE_NAT_TERM_BINARY = prove
 (`!S cval env Gamma c a b t. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env c (EForall(EConst natName [])(EForall(EConst natName [])(EConst t []))) /\
   GInferSem S cval env Gamma a (EConst natName []) /\ GInferSem S cval env Gamma b (EConst natName []) ==>
   GInferSem S cval env Gamma (EApp(EApp(EConst c [])a)b)(EConst t [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma (EConst c [])(EForall(EConst natName [])(EForall(EConst natName [])(EConst t [])))`
    ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma (EApp(EConst c [])a)(EForall(EConst natName [])(EConst t []))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;`EConst c []`;`a:kexpr`;
     `EConst natName []`;`EForall(EConst natName [])(EConst t [])`] SOURCE_GINFER_APPLY) THEN ASM_REWRITE_TAC[inst0; inst]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;`EApp(EConst c [])a`;`b:kexpr`;
    `EConst natName []`;`EConst t []`] SOURCE_GINFER_APPLY) THEN ASM_REWRITE_TAC[inst0; inst]);;
let SOURCE_NAT_TERM_VARIABLE0 = prove
 (`!S cval env. GInferSem S cval env source_natEquationContext (EBVar 1)(EConst natName [])`,
  REPEAT GEN_TAC THEN MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_natEquationContext`;
    `1`;`EConst natName []`] GINFER_BVAR_SOUND) THEN
  REWRITE_TAC[SOURCE_NAT_EQUATION_CONTEXT; ctx_lookup; liftN] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NAT_TERM_VARIABLE1 = prove
 (`!S cval env. GInferSem S cval env source_natEquationContext (EBVar 0)(EConst natName [])`,
  REPEAT GEN_TAC THEN MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_natEquationContext`;
    `0`;`EConst natName []`] GINFER_BVAR_SOUND) THEN
  REWRITE_TAC[SOURCE_NAT_EQUATION_CONTEXT; ctx_lookup; liftN]);;
let source_nat_term_typing_theorems = [
 "SOURCE_NAT_TERM_CONSTANT",SOURCE_NAT_TERM_CONSTANT;
 "SOURCE_NAT_TERM_UNARY",SOURCE_NAT_TERM_UNARY;
 "SOURCE_NAT_TERM_BINARY",SOURCE_NAT_TERM_BINARY;
 "SOURCE_NAT_TERM_VARIABLE0",SOURCE_NAT_TERM_VARIABLE0;
 "SOURCE_NAT_TERM_VARIABLE1",SOURCE_NAT_TERM_VARIABLE1];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT TERM TYPING VERIFIED] %s\n%!" name) source_nat_term_typing_theorems;;
