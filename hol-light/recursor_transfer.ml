(* Source-style graded readings survive a fresh constant installation. *)
open Con_leche;;
open Spine_model;;
let GRADED_INTERP_EXTEND = prove
 (`!e S cval env ci value phi rho. Env_find env (ci_name ci) = NONE /\ GradedDenoted S cval env e phi rho
    ==> interp S (extend_cval (ci_name ci) value cval) (MK_env (CONS ci (env_consts env)) (env_tables env)) e phi rho =
      interp S cval env e phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:kexpr`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `ci:constant_info`;
    `[]:proj_entry list`; `value:(kname->num)->V`; `phi:kname->num`; `rho:num->V`] INTERP_WELLDENOTED_EXTEND) THEN
  ASM_SIMP_TAC[APPEND_NIL; GRADED_STRUCTURAL]);;
let () = Printf.printf "[RECURSOR TRANSFER] GRADED_EXTEND\n%!";;
let GRADED_EXTEND = prove
 (`!e S cval env ci value phi rho. Env_find env (ci_name ci) = NONE /\ GradedDenoted S cval env e phi rho
    ==> GradedDenoted S (extend_cval (ci_name ci) value cval)
      (MK_env (CONS ci (env_consts env)) (env_tables env)) e phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[GradedDenoted]; REWRITE_TAC[GradedDenoted]; REWRITE_TAC[GradedDenoted];
    REWRITE_TAC[GradedDenoted] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `ci':constant_info` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`env:kenv`; `ci:constant_info`; `env_tables env`; `a0:kname`; `ci':constant_info`] ENV_FIND_EXTEND_SOME) THEN
    ASM_REWRITE_TAC[APPEND_NIL];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GRADED_INTERP_EXTEND] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GRADED_INTERP_EXTEND] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GRADED_INTERP_EXTEND] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GRADED_INTERP_EXTEND] THEN ASM_MESON_TAC[];
    REWRITE_TAC[GradedDenoted] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:kliteral`; `env:kenv`; `ci:constant_info`; `env_tables env`] WELLDENOTED_LIT_EXTEND) THEN
    ASM_REWRITE_TAC[APPEND_NIL];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted; ENV_FINDPROJ; env_tables] THEN
    ASM_MESON_TAC[]]);;
let GradedTransfer = new_definition
 `GradedTransfer S cval env cval' env' <=> !e phi rho. GradedDenoted S cval env e phi rho ==>
    GradedDenoted S cval' env' e phi rho /\ interp S cval' env' e phi rho = interp S cval env e phi rho`;;
let GRADED_TRANSFER_FRESH = prove
 (`!S cval env ci value. Env_find env (ci_name ci) = NONE ==>
    GradedTransfer S cval env (extend_cval (ci_name ci) value cval) (MK_env (CONS ci (env_consts env)) (env_tables env))`,
  REWRITE_TAC[GradedTransfer] THEN MESON_TAC[GRADED_EXTEND; GRADED_INTERP_EXTEND]);;
let CLOSED_GRADED_READING_TRANSFER = prove
 (`!S cval env cval' env' phi e v. GradedTransfer S cval env cval' env' /\
    (!rho. GradedDenoted S cval env e phi rho /\ interp S cval env e phi rho = v)
    ==> !rho. GradedDenoted S cval' env' e phi rho /\ interp S cval' env' e phi rho = v`,
  REWRITE_TAC[GradedTransfer] THEN MESON_TAC[]);;
let () = Printf.printf "[RECURSOR TRANSFER] TELEFIT_TRANSFER_IFF\n%!";;
let TELEFIT_TRANSFER_IFF = prove
 (`!xs S cval env cval' env' phi rho ty rest. GradedTransfer S cval env cval' env' /\ GradedDenoted S cval env ty phi rho ==>
    (teleFit S cval env phi rho ty xs rest <=> teleFit S cval' env' phi rho ty xs rest)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GradedTransfer] THEN STRIP_TAC THEN
    SUBGOAL_THEN `interp S cval' env' ty phi rho = interp S cval env ty phi rho` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[TELEFIT_NIL_INV; CONJUNCT1 teleFit_RULES]];
    POP_ASSUM(LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
        `rho:num->V`; `ty:kexpr`; `h:V`; `t:V list`; `rest:V`] TELEFIT_CONS_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr` (X_CHOOSE_THEN `B:kexpr` STRIP_ASSUME_TAC)) THEN
      SUBST_ALL_TAC(ASSUME `ty = EForall A B`) THEN RULE_ASSUM_TAC(REWRITE_RULE[GradedDenoted]) THEN
      SUBGOAL_THEN `interp S cval' env' A phi rho = interp S cval env A phi rho` ASSUME_TAC THENL
       [ASM_MESON_TAC[GradedTransfer]; ALL_TAC] THEN
      USE_THEN "ih" (MP_TAC o ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
        `cval':kname->(kname->num)->V`; `env':kenv`; `phi:kname->num`; `vpush h (rho:num->V)`; `B:kexpr`; `rest:V`]) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC(CONJUNCT2 teleFit_RULES) THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL [`S:st_ops`; `cval':kname->(kname->num)->V`; `env':kenv`; `phi:kname->num`;
        `rho:num->V`; `ty:kexpr`; `h:V`; `t:V list`; `rest:V`] TELEFIT_CONS_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr` (X_CHOOSE_THEN `B:kexpr` STRIP_ASSUME_TAC)) THEN
      SUBST_ALL_TAC(ASSUME `ty = EForall A B`) THEN RULE_ASSUM_TAC(REWRITE_RULE[GradedDenoted]) THEN
      SUBGOAL_THEN `interp S cval' env' A phi rho = interp S cval env A phi rho` ASSUME_TAC THENL
       [ASM_MESON_TAC[GradedTransfer]; ALL_TAC] THEN
      SUBGOAL_THEN `st_mem S h (interp S cval env A phi rho)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      USE_THEN "ih" (MP_TAC o ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
        `cval':kname->(kname->num)->V`; `env':kenv`; `phi:kname->num`; `vpush h (rho:num->V)`; `B:kexpr`; `rest:V`]) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC(CONJUNCT2 teleFit_RULES) THEN ASM_MESON_TAC[]]]);;
let TELEFIT_FRESH_EXTENSION_IFF = prove
 (`!xs S cval env ci value phi rho ty rest. Env_find env (ci_name ci) = NONE /\ GradedDenoted S cval env ty phi rho ==>
    (teleFit S cval env phi rho ty xs rest <=>
      teleFit S (extend_cval (ci_name ci) value cval) (MK_env (CONS ci (env_consts env)) (env_tables env)) phi rho ty xs rest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TELEFIT_TRANSFER_IFF THEN
  ASM_SIMP_TAC[GRADED_TRANSFER_FRESH]);;
let recursor_transfer_theorems = [
  "GRADED_INTERP_EXTEND",GRADED_INTERP_EXTEND; "GRADED_EXTEND",GRADED_EXTEND;
  "GRADED_TRANSFER_FRESH",GRADED_TRANSFER_FRESH; "CLOSED_GRADED_READING_TRANSFER",CLOSED_GRADED_READING_TRANSFER;
  "TELEFIT_TRANSFER_IFF",TELEFIT_TRANSFER_IFF; "TELEFIT_FRESH_EXTENSION_IFF",TELEFIT_FRESH_EXTENSION_IFF
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[RECURSOR TRANSFER VERIFIED] %s\n%!" name) recursor_transfer_theorems;;
