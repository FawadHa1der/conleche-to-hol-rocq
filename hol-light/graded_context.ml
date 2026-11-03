(* Graded contexts and substitutions for the source checker soundness proof. *)
open Con_leche;;
open Spine_model;;
let GRADED_EXT = prove
 (`!e S cval env phi rho1 rho2. (!i. rho1 i = rho2 i) ==>
    (GradedDenoted S cval env e phi rho1 <=> GradedDenoted S cval env e phi rho2)`,
  REWRITE_TAC[GSYM FUN_EQ_THM] THEN MESON_TAC[]);;

let GSAT_EXT = prove
 (`!Gamma S cval env phi rho1 rho2.
     (!i. rho1 i = rho2 i)
     ==> (GSat S cval env Gamma phi rho1 <=> GSat S cval env Gamma phi rho2)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[GSat] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!i. shiftE 1 0 rho1 i = shiftE 1 0 rho2 i` ASSUME_TAC THENL
  [GEN_TAC THEN REWRITE_TAC[shiftE; LT] THEN ASM_REWRITE_TAC[];
   SUBGOAL_THEN `interp S cval env h phi (shiftE 1 0 rho1) = interp S cval env h phi (shiftE 1 0 rho2)` SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `GradedDenoted S cval env h phi (shiftE 1 0 rho1) <=> GradedDenoted S cval env h phi (shiftE 1 0 rho2)` SUBST1_TAC THENL
    [MATCH_MP_TAC GRADED_EXT THEN ASM_REWRITE_TAC[];
     SUBGOAL_THEN `GSat S cval env t phi (shiftE 1 0 rho1) <=> GSat S cval env t phi (shiftE 1 0 rho2)` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]]]);;

let GSAT_CONS = prove
 (`!S cval env A Gamma phi x rho.
     GSat S cval env (CONS A Gamma) phi (vpush x rho) <=>
     GSat S cval env Gamma phi rho /\
     GradedDenoted S cval env A phi rho /\
     st_IsTy S (interp S cval env A phi rho) /\
     st_mem S x (interp S cval env A phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSat; vpush] THEN
  SUBGOAL_THEN `interp S cval env A phi (shiftE 1 0 (vpush x rho)) = interp S cval env A phi rho` SUBST1_TAC THENL
  [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_ZERO_PUSH];
   SUBGOAL_THEN `GradedDenoted S cval env A phi (shiftE 1 0 (vpush x rho)) <=> GradedDenoted S cval env A phi rho` SUBST1_TAC THENL
   [MATCH_MP_TAC GRADED_EXT THEN REWRITE_TAC[SHIFTE_ZERO_PUSH];
    SUBGOAL_THEN `GSat S cval env Gamma phi (shiftE 1 0 (vpush x rho)) <=> GSat S cval env Gamma phi rho` SUBST1_TAC THENL
    [MATCH_MP_TAC GSAT_EXT THEN REWRITE_TAC[SHIFTE_ZERO_PUSH];
     REFL_TAC]]]);;

let GSAT_LOOKUP = prove
 (`!Gamma i A S cval env phi rho.
     GSat S cval env Gamma phi rho /\
     ctx_lookup Gamma i = SOME A
     ==> GradedDenoted S cval env A phi (shiftE (SUC i) 0 rho) /\
         st_IsTy S (interp S cval env A phi (shiftE (SUC i) 0 rho)) /\
         st_mem S (rho i) (interp S cval env A phi (shiftE (SUC i) 0 rho))`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[ctx_lookup; distinctness "option"];
   REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[ctx_lookup; GSat; injectivity "option"; GSYM ONE] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ctx_lookup; NOT_SUC; SUC_SUB1; GSat] THEN STRIP_TAC THEN
    SUBGOAL_THEN
      `GradedDenoted S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho)) /\
       st_IsTy S (interp S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho))) /\
       st_mem S (shiftE 1 0 rho n) (interp S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho)))`
       MP_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     REWRITE_TAC[SHIFTE_1_AT] THEN
     SUBGOAL_THEN
       `interp S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho)) =
        interp S cval env A phi (shiftE (SUC (SUC n)) 0 rho)`
       SUBST1_TAC THENL
     [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_ADD_1];
      SUBGOAL_THEN
        `GradedDenoted S cval env A phi (shiftE (SUC n) 0 (shiftE 1 0 rho)) <=>
         GradedDenoted S cval env A phi (shiftE (SUC (SUC n)) 0 rho)`
        SUBST1_TAC THENL
      [MATCH_MP_TAC GRADED_EXT THEN REWRITE_TAC[SHIFTE_ADD_1];
       REWRITE_TAC[]]]]]]);;
let VPUSH_SHIFTE_FUN = prove
 (`!x:V rho n k. vpush x (shiftE n k rho) = shiftE n (SUC k) (vpush x rho)`,
  REWRITE_TAC[FUN_EQ_THM; VPUSH_SHIFTE]);;
let SHIFTE_SUCC_PUSH_FUN = prove
 (`!x:V rho k. shiftE (SUC k) 0 (vpush x rho) = shiftE k 0 rho`,
  REWRITE_TAC[FUN_EQ_THM; SHIFTE_SUCC_PUSH]);;
let VPUSH_INSTE_FUN = prove
 (`!x:V rho a k. vpush x (instE a k rho) = instE a (SUC k) (vpush x rho)`,
  REWRITE_TAC[FUN_EQ_THM; VPUSH_INSTE]);;
let () = Printf.printf "[GRADED CONTEXT] GRADED_LIFTN\n%!";;
let GRADED_LIFTN = prove
 (`!e S cval env phi n k rho. GradedDenoted S cval env (liftN n k e) phi rho <=>
    GradedDenoted S cval env e phi (shiftE n k rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[liftN; GradedDenoted] THEN COND_CASES_TAC THEN REWRITE_TAC[GradedDenoted];
    REWRITE_TAC[liftN; GradedDenoted]; REWRITE_TAC[liftN; GradedDenoted]; REWRITE_TAC[liftN; GradedDenoted];
    STRIP_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[liftN; GradedDenoted; INTERP_LIFTN];
    STRIP_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[liftN; GradedDenoted; INTERP_LIFTN; GSYM VPUSH_SHIFTE_FUN];
    STRIP_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[liftN; GradedDenoted; INTERP_LIFTN; GSYM VPUSH_SHIFTE_FUN];
    STRIP_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[liftN; GradedDenoted; INTERP_LIFTN; GSYM VPUSH_SHIFTE_FUN];
    REWRITE_TAC[liftN; GradedDenoted];
    STRIP_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[liftN; GradedDenoted]]);;
let () = Printf.printf "[GRADED CONTEXT] GRADED_INST\n%!";;
let GRADED_INST = prove
 (`!e S cval env phi a k rho. GradedDenoted S cval env a phi (shiftE k 0 rho) ==>
    (GradedDenoted S cval env (inst e a k) phi rho <=>
      GradedDenoted S cval env e phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[inst; GradedDenoted] THEN COND_CASES_TAC THEN REWRITE_TAC[GradedDenoted] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[GradedDenoted; GRADED_LIFTN];
    REWRITE_TAC[inst; GradedDenoted]; REWRITE_TAC[inst; GradedDenoted]; REWRITE_TAC[inst; GradedDenoted];
    STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[inst; GradedDenoted; INTERP_INST];
    STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[inst; GradedDenoted; INTERP_INST; SHIFTE_SUCC_PUSH_FUN; GSYM VPUSH_INSTE_FUN];
    STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[inst; GradedDenoted; INTERP_INST; SHIFTE_SUCC_PUSH_FUN; GSYM VPUSH_INSTE_FUN];
    STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[inst; GradedDenoted; INTERP_INST; SHIFTE_SUCC_PUSH_FUN; GSYM VPUSH_INSTE_FUN];
    REWRITE_TAC[inst; GradedDenoted];
    STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[inst; GradedDenoted]]);;
let SHIFTE_ZERO_FUN = prove
 (`!rho:num->V. shiftE 0 0 rho = rho`, REWRITE_TAC[FUN_EQ_THM; SHIFTE_ZERO]);;
let INSTE_ZERO_FUN = prove
 (`!a:V rho. instE a 0 rho = vpush a rho`, REWRITE_TAC[FUN_EQ_THM; INSTE_ZERO]);;
let GRADED_INST0 = prove
 (`!b a S cval env phi rho. GradedDenoted S cval env a phi rho ==>
    (GradedDenoted S cval env (inst0 b a) phi rho <=> GradedDenoted S cval env b phi (vpush (interp S cval env a phi rho) rho))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[inst0] THEN
  MP_TAC(ISPECL [`b:kexpr`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
    `a:kexpr`; `0`; `rho:num->V`] GRADED_INST) THEN ASM_REWRITE_TAC[SHIFTE_ZERO_FUN; INSTE_ZERO_FUN]);;
let graded_context_theorems = [
  "GRADED_EXT",GRADED_EXT; "GSAT_EXT",GSAT_EXT; "GSAT_CONS",GSAT_CONS; "GSAT_LOOKUP",GSAT_LOOKUP;
  "GRADED_LIFTN",GRADED_LIFTN; "GRADED_INST",GRADED_INST; "GRADED_INST0",GRADED_INST0
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[GRADED CONTEXT VERIFIED] %s\n%!" name) graded_context_theorems;;
