(* Instantiate checked equations in the exact two-variable literal context. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_literal_sound;;
open Source_native_values;;
open Source_nat_pins;;
open Source_nat_context;;
open Source_nat_invariant;;
open Source_nat_recurrence;;
let SOURCE_NAT_VALUE = new_definition
 `source_natValue S cval env phi c=interp S cval env (EConst c [])phi(\i. st_empty S)`;;
let SOURCE_NAT_NUMBER = new_definition
 `source_natNumber S cval phi n=interp_natLit S cval phi n`;;
let SOURCE_NAT_CONSTANT_READING = prove
 (`!S cval env phi rho c. interp S cval env (EConst c [])phi rho=source_natValue S cval env phi c`,
  REWRITE_TAC[SOURCE_NAT_VALUE; interp]);;
let SOURCE_NAT_LITERAL_READING = prove
 (`!S cval env phi rho n. interp S cval env (ELit(LitNat n))phi rho=source_natNumber S cval phi n`,
  REWRITE_TAC[SOURCE_NAT_NUMBER; interp; interp_lit]);;
let SOURCE_NAT_VALUE_ZERO = prove
 (`!S cval env phi. source_natLitSupported env ==>
   source_natValue S cval env phi natZeroName=source_natNumber S cval phi 0`,
  MESON_TAC[SOURCE_NATIVE_ZERO_VALUE; SOURCE_NAT_CONSTANT_READING; SOURCE_NAT_LITERAL_READING]);;
let SOURCE_NAT_VALUE_SUCC = prove
 (`!S cval env phi n. source_natLitSupported env ==>
   source_natOp1(st_app S)(source_natValue S cval env phi)natSuccName(source_natNumber S cval phi n)=source_natNumber S cval phi(SUC n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`\i:num. st_empty S`;`n:num`]
    SOURCE_NATIVE_SUCC_VALUE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[el 4(CONJUNCTS interp); SOURCE_NAT_CONSTANT_READING; SOURCE_NAT_LITERAL_READING; SOURCE_NAT_OP1]);;
let SOURCE_NAT_NUMBER_MEMBER = prove
 (`!S cval env phi n. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env ==>
   st_mem S (source_natNumber S cval phi n)(source_natValue S cval env phi natName)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GInferSem S cval env [] (ELit(LitNat n))(EConst natName [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GINFER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`[]:kexpr list`;`ELit(LitNat n)`;
    `EConst natName []`;`phi:kname->num`;`\i:num. st_empty S`] GINFER_AT) THEN
  ASM_REWRITE_TAC[GSat; SOURCE_NAT_CONSTANT_READING; SOURCE_NAT_LITERAL_READING] THEN MESON_TAC[]);;
let SOURCE_NAT_GROUND_CONTEXT = prove
 (`!S cval env phi n k. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env ==>
   GSat S cval env source_natEquationContext phi
    (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_monoDecl env natName(ESort(LSucc LZero))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD]; ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NAT_CONTEXT_SAT; num_CONV `1`; vpush; SOURCE_NAT_CONSTANT_READING; SOURCE_NAT_NUMBER_MEMBER] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[SOURCE_NAT_NUMBER_MEMBER]);;
let SOURCE_NAT_CERTIFIED_GROUND = prove
 (`!S cval env phi c n k. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   MEM c source_natOpNames /\ source_natOpStored env c ==>
   ALL(\ab. interp S cval env(source_readAt 2(FST ab))phi
       (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))=
     interp S cval env(source_readAt 2(SND ab))phi
       (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S))))(source_natOpEquations 0 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  ASM_MESON_TAC[SOURCE_NAT_CERTIFIED; SOURCE_NAT_HOLDS; SOURCE_NAT_GROUND_CONTEXT; SOURCE_NAT_GUARD_LITERAL]);;
let source_nat_ground_context_theorems = [
 "SOURCE_NAT_CONSTANT_READING",SOURCE_NAT_CONSTANT_READING;
 "SOURCE_NAT_LITERAL_READING",SOURCE_NAT_LITERAL_READING;
 "SOURCE_NAT_VALUE_ZERO",SOURCE_NAT_VALUE_ZERO;
 "SOURCE_NAT_VALUE_SUCC",SOURCE_NAT_VALUE_SUCC;
 "SOURCE_NAT_NUMBER_MEMBER",SOURCE_NAT_NUMBER_MEMBER;
 "SOURCE_NAT_GROUND_CONTEXT",SOURCE_NAT_GROUND_CONTEXT;
 "SOURCE_NAT_CERTIFIED_GROUND",SOURCE_NAT_CERTIFIED_GROUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT GROUND CONTEXT VERIFIED] %s\n%!" name) source_nat_ground_context_theorems;;
