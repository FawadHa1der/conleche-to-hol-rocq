(* Two compared telescopes retain their own annotations. Equal domain
   readings let both openings use the same satisfying semantic context. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_context;;
open Source_full;;
open Source_iota_fit;;
let SOURCE_CONTEXT_TYPE = new_definition
 `source_contextType S cval env phi Gamma d e <=>
   source_frame d e /\ source_ctxOkS S cval env phi d Gamma e /\
   !rho. GSat S cval env Gamma phi rho ==>
    source_leavesGr S cval env phi d e rho /\ source_gradedTy S cval env phi rho(source_readAt d e)`;;
let SOURCE_CONTEXT_OPEN_EQUAL = prove
 (`!S cval env phi d Gamma A A' body.
   source_ctxOkS S cval env phi d Gamma A' /\ source_ctxOkS S cval env phi d Gamma body /\
   source_frame d A' /\ source_leavesBounded body /\
   (!rho. GSat S cval env Gamma phi rho ==>
    interp S cval env(source_readAt d A')phi rho=interp S cval env(source_readAt d A)phi rho) ==>
   source_ctxOkS S cval env phi(SUC d)(CONS(source_readAt d A)Gamma)(source_inst1(EFVar d A')0 body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CTX_INSTANTIATE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_WEAKEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi(SUC d)(CONS(source_readAt d A)Gamma)A'` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_WEAKEN THEN ASM_MESON_TAC[SOURCE_FRAME];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CTXOKS;SOURCE_FVARLEAVES;MEM;PAIR_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[SUC_SUB1;SUB_REFL;LT] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME];ALL_TAC] THEN
    EXISTS_TAC `source_readAt d A` THEN REWRITE_TAC[ctx_lookup;GSYM ONE] THEN
    X_GEN_TAC `rho:num->V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_fvarRange A'<=d /\ source_bvarBound A'=0` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_READ_NEXT;INTERP_LIFTN] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[GSat];
    ASM_MESON_TAC[]]);;
let SOURCE_CONTEXT_TYPE_DOMAIN = prove
 (`!S cval env phi Gamma d A B. source_contextType S cval env phi Gamma d(EForall A B) ==>
   source_contextType S cval env phi Gamma d A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONTEXT_TYPE;SOURCE_FRAME_PI_PARTS;SOURCE_CTX_PI;SOURCE_LEAVES_GR_PI] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_IOTA_DOMAIN_GRADED;SOURCE_GRADEDTY]);;
let SOURCE_PUSH_SHIFT_ETA = prove
 (`!rho:num->V. vpush(rho 0)(shiftE 1 0 rho)=rho`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN REWRITE_TAC[vpush;shiftE;LT;ADD_CLAUSES;ONE]);;
let SOURCE_CONTEXT_TYPE_OPEN_EQUAL = prove
 (`!S cval env phi Gamma d A A' body.
   source_contextType S cval env phi Gamma d(EForall A' body) /\
   (!rho. GSat S cval env Gamma phi rho ==>
    interp S cval env(source_readAt d A')phi rho=interp S cval env(source_readAt d A)phi rho) ==>
   source_contextType S cval env phi(CONS(source_readAt d A)Gamma)(SUC d)(source_inst1(EFVar d A')0 body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONTEXT_TYPE;SOURCE_FRAME_PI_PARTS;SOURCE_CTX_PI] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTEXT_OPEN_EQUAL THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `rho:num->V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `GSat S cval env Gamma phi(shiftE 1 0 rho)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GSat];ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi d(EForall A' body)(shiftE 1 0 rho) /\
    source_gradedTy S cval env phi(shiftE 1 0 rho)(source_readAt d(EForall A' body))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi(shiftE 1 0 rho)(source_readAt d A')` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IOTA_DOMAIN_GRADED;SOURCE_GRADEDTY];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(rho 0)(interp S cval env(source_readAt d A')phi(shiftE 1 0 rho))` ASSUME_TAC THENL
   [ASM_MESON_TAC[GSat];ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
     `Gamma:kexpr list`;`A':kexpr`;`body:kexpr`;`shiftE 1 0 rho`;`(rho:num->V)0`] SOURCE_LEAVES_GR_OPEN) THEN
    ASM_REWRITE_TAC[SOURCE_PUSH_SHIFT_ETA] THEN ASM_MESON_TAC[SOURCE_LEAVES_GR_PI];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt(SUC d)(source_inst1(EFVar d A')0 body)=source_closeN d 1 body` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN
    MATCH_MP_TAC(REWRITE_RULE[GSYM ONE](ISPECL[`body:kexpr`;`d:num`;`A':kexpr`;`0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  UNDISCH_TAC `source_gradedTy S cval env phi(shiftE 1 0 rho)(source_readAt d(EForall A' body))` THEN
  REWRITE_TAC[SOURCE_GRADEDTY;SOURCE_READ_AT;SOURCE_CLOSEN;GradedDenoted;GSYM ONE] THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_MESON_TAC[SOURCE_PUSH_SHIFT_ETA]);;
let source_parameter_context_type_theorems = [
 "SOURCE_CONTEXT_OPEN_EQUAL",SOURCE_CONTEXT_OPEN_EQUAL;
 "SOURCE_CONTEXT_TYPE_DOMAIN",SOURCE_CONTEXT_TYPE_DOMAIN;
 "SOURCE_PUSH_SHIFT_ETA",SOURCE_PUSH_SHIFT_ETA;
 "SOURCE_CONTEXT_TYPE_OPEN_EQUAL",SOURCE_CONTEXT_TYPE_OPEN_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PARAMETER CONTEXT TYPE VERIFIED] %s\n%!" name)source_parameter_context_type_theorems;;
