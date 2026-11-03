(* Persistent value-level contracts for plain constructor-directed rules.
   Guarded indexed Prop rules need their separate guarded contract. *)
open Con_leche;;
open Spine_model;;
open Recursor_transfer;;
let rule_take = new_recursive_definition num_RECURSION
 `(!xs:A list. rule_take 0 xs = []) /\
  (!n xs:A list. rule_take (SUC n) xs = match xs with [] -> [] | CONS x xt -> CONS x (rule_take n xt))`;;
let rule_drop = new_recursive_definition num_RECURSION
 `(!xs:A list. rule_drop 0 xs = xs) /\
  (!n xs:A list. rule_drop (SUC n) xs = match xs with [] -> [] | CONS x xt -> rule_drop n xt)`;;
let RULE_MAP_TAKE = prove
 (`!n (f:A->B) xs. MAP f (rule_take n xs) = rule_take n (MAP f xs)`,
  INDUCT_TAC THEN REWRITE_TAC[rule_take; MAP] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:A list` (cases "list")) THEN ASM_REWRITE_TAC[rule_take; MAP]);;
let RULE_MAP_DROP = prove
 (`!n (f:A->B) xs. MAP f (rule_drop n xs) = rule_drop n (MAP f xs)`,
  INDUCT_TAC THEN REWRITE_TAC[rule_drop; MAP] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:A list` (cases "list")) THEN ASM_REWRITE_TAC[rule_drop; MAP]);;
let RULE_ALL_TAKE_DROP = prove
 (`!n (p:A->bool) xs. ALL p xs ==> ALL p (rule_take n xs) /\ ALL p (rule_drop n xs)`,
  INDUCT_TAC THEN REWRITE_TAC[rule_take; rule_drop; ALL] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:A list` (cases "list")) THEN ASM_SIMP_TAC[rule_take; rule_drop; ALL]);;
let PlainRuleLaw = new_definition
 `PlainRuleLaw S cval env phi recTy ctorTy rhs rv cv rhsV major prefix ctorParams ctorFields <=>
    (!rho. GradedDenoted S cval env recTy phi rho) /\
    (!rho. GradedDenoted S cval env ctorTy phi rho) /\
    (!rho. GradedDenoted S cval env rhs phi rho /\ interp S cval env rhs phi rho = rhsV) /\
    (!rho xs ys restR restC. LENGTH xs = major /\ LENGTH ys = ctorParams + ctorFields /\
      teleFit S cval env phi rho recTy (APPEND xs [spine_apps S cv ys]) restR /\
      teleFit S cval env phi rho ctorTy ys restC ==>
      spine_apps S rv (APPEND xs [spine_apps S cv ys]) =
        spine_apps S rhsV (APPEND (rule_take prefix xs) (rule_drop ctorParams ys)) /\
      spine_slots S rhsV (APPEND (rule_take prefix xs) (rule_drop ctorParams ys)))`;;
let () = Printf.printf "[PLAIN RULE] PLAIN_RULE_TRANSFER\n%!";;
let PLAIN_RULE_TRANSFER = prove
 (`!S cval env cval' env' phi recTy ctorTy rhs rv cv rhsV major prefix cp cf.
    GradedTransfer S cval env cval' env' /\ PlainRuleLaw S cval env phi recTy ctorTy rhs rv cv rhsV major prefix cp cf
    ==> PlainRuleLaw S cval' env' phi recTy ctorTy rhs rv cv rhsV major prefix cp cf`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o REWRITE_RULE[PlainRuleLaw])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "recTy") (CONJUNCTS_THEN2 (LABEL_TAC "ctorTy")
    (CONJUNCTS_THEN2 (LABEL_TAC "rhs") (LABEL_TAC "compute")))) THEN
  REWRITE_TAC[PlainRuleLaw] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "recTy" MP_TAC THEN ASM_MESON_TAC[GradedTransfer];
    USE_THEN "ctorTy" MP_TAC THEN ASM_MESON_TAC[GradedTransfer];
    MATCH_MP_TAC CLOSED_GRADED_READING_TRANSFER THEN MAP_EVERY EXISTS_TAC [`cval:kname->(kname->num)->V`; `env:kenv`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "rhs" ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "compute" (MATCH_MP_TAC o ISPECL [`rho:num->V`; `xs:V list`; `ys:V list`; `restR:V`; `restC:V`]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`APPEND (xs:V list) [spine_apps S cv ys]`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
        `cval':kname->(kname->num)->V`; `env':kenv`; `phi:kname->num`; `rho:num->V`; `recTy:kexpr`; `restR:V`] TELEFIT_TRANSFER_IFF) THEN
      USE_THEN "recTy" MP_TAC THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL [`ys:V list`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
        `cval':kname->(kname->num)->V`; `env':kenv`; `phi:kname->num`; `rho:num->V`; `ctorTy:kexpr`; `restC:V`] TELEFIT_TRANSFER_IFF) THEN
      USE_THEN "ctorTy" MP_TAC THEN ASM_MESON_TAC[]]]);;
let PLAIN_RULE_FRESH_EXTENSION = prove
 (`!S cval env ci value phi recTy ctorTy rhs rv cv rhsV major prefix cp cf.
    Env_find env (ci_name ci) = NONE /\ PlainRuleLaw S cval env phi recTy ctorTy rhs rv cv rhsV major prefix cp cf
    ==> PlainRuleLaw S (extend_cval (ci_name ci) value cval) (MK_env (CONS ci (env_consts env)) (env_tables env))
      phi recTy ctorTy rhs rv cv rhsV major prefix cp cf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC PLAIN_RULE_TRANSFER THEN
  MAP_EVERY EXISTS_TAC [`cval:kname->(kname->num)->V`; `env:kenv`] THEN ASM_SIMP_TAC[GRADED_TRANSFER_FRESH]);;
let () = Printf.printf "[PLAIN RULE] PLAIN_RULE_REDUCT_GRADED\n%!";;
let PLAIN_RULE_REDUCT_GRADED = prove
 (`!S cval env phi recTy ctorTy rhs rv cv rhsV major prefix cp cf rho xs ys restR restC.
    PlainRuleLaw S cval env phi recTy ctorTy rhs rv cv rhsV major prefix cp cf /\
    LENGTH xs = major /\ LENGTH ys = cp + cf /\
    ALL (\e. GradedDenoted S cval env e phi rho) xs /\ ALL (\e. GradedDenoted S cval env e phi rho) ys /\
    teleFit S cval env phi rho recTy
      (APPEND (MAP (\e. interp S cval env e phi rho) xs) [spine_apps S cv (MAP (\e. interp S cval env e phi rho) ys)]) restR /\
    teleFit S cval env phi rho ctorTy (MAP (\e. interp S cval env e phi rho) ys) restC
    ==> GradedDenoted S cval env (mkAppN rhs (APPEND (rule_take prefix xs) (rule_drop cp ys))) phi rho /\
      spine_apps S rv (APPEND (MAP (\e. interp S cval env e phi rho) xs)
        [spine_apps S cv (MAP (\e. interp S cval env e phi rho) ys)]) =
      interp S cval env (mkAppN rhs (APPEND (rule_take prefix xs) (rule_drop cp ys))) phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PlainRuleLaw] THEN STRIP_TAC THEN
  SUBGOAL_THEN `spine_apps S rv (APPEND (MAP (\e. interp S cval env e phi rho) xs)
    [spine_apps S cv (MAP (\e. interp S cval env e phi rho) ys)]) =
    spine_apps S rhsV (APPEND (rule_take prefix (MAP (\e. interp S cval env e phi rho) xs))
      (rule_drop cp (MAP (\e. interp S cval env e phi rho) ys))) /\
    spine_slots S rhsV (APPEND (rule_take prefix (MAP (\e. interp S cval env e phi rho) xs))
      (rule_drop cp (MAP (\e. interp S cval env e phi rho) ys)))` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`rho:num->V`; `restR:V`; `restC:V`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\e. GradedDenoted S cval env e phi rho) (APPEND (rule_take prefix xs) (rule_drop cp ys))` ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`prefix:num`; `\e:kexpr. GradedDenoted S cval env e phi rho`; `xs:kexpr list`] RULE_ALL_TAKE_DROP) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`cp:num`; `\e:kexpr. GradedDenoted S cval env e phi rho`; `ys:kexpr list`] RULE_ALL_TAKE_DROP) THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_SPINE_OF_SLOTS THEN ASM_SIMP_TAC[MAP_APPEND; RULE_MAP_TAKE; RULE_MAP_DROP];
    ASM_SIMP_TAC[SPINE_INTERP_APPS; MAP_APPEND; RULE_MAP_TAKE; RULE_MAP_DROP]]);;
let plain_rule_theorems = [
  "RULE_MAP_TAKE",RULE_MAP_TAKE; "RULE_MAP_DROP",RULE_MAP_DROP; "RULE_ALL_TAKE_DROP",RULE_ALL_TAKE_DROP;
  "PLAIN_RULE_TRANSFER",PLAIN_RULE_TRANSFER; "PLAIN_RULE_FRESH_EXTENSION",PLAIN_RULE_FRESH_EXTENSION;
  "PLAIN_RULE_REDUCT_GRADED",PLAIN_RULE_REDUCT_GRADED
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[PLAIN RULE VERIFIED] %s\n%!" name) plain_rule_theorems;;
