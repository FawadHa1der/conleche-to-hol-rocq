(* Pinned Kernel/Level.lean algorithm. Signed offsets use (positive,negative):
   eval l + negative <= eval r + positive. Successor branches increment the
   corresponding side; this avoids importing real arithmetic just for Int. *)
open Con_leche;;
let UC_SUBST_HEAD = new_recursive_definition list_RECURSION
 `(!k rest n. uc_subst_head [] k rest n = LParam n) /\
  (!v vs k rest n. uc_subst_head (CONS v vs) k rest n = if k = n then v else rest vs n)`;;
let UC_SUBST_GO = new_recursive_definition list_RECURSION
 `(!vs n. uc_subst_go [] vs n = LParam n) /\
  (!k ks vs n. uc_subst_go (CONS k ks) vs n = uc_subst_head vs k (uc_subst_go ks) n)`;;
let UC_SUBST = new_recursive_definition level_RECURSION
 `(!ks vs. uc_subst ks vs LZero = LZero) /\
  (!ks vs l. uc_subst ks vs (LSucc l) = LSucc (uc_subst ks vs l)) /\
  (!ks vs a b. uc_subst ks vs (LMax a b) = LMax (uc_subst ks vs a) (uc_subst ks vs b)) /\
  (!ks vs a b. uc_subst ks vs (LIMax a b) = LIMax (uc_subst ks vs a) (uc_subst ks vs b)) /\
  (!ks vs n. uc_subst ks vs (LParam n) = uc_subst_go ks vs n)`;;
let UC_COMBINING = new_recursive_definition level_RECURSION
 `(!r. uc_combining LZero r = r) /\
  (!l r. uc_combining (LSucc l) r = match r with
    | LZero -> LSucc l | LSucc s -> LSucc (uc_combining l s) | _ -> LMax (LSucc l) r) /\
  (!a b r. uc_combining (LMax a b) r = if r = LZero then LMax a b else LMax (LMax a b) r) /\
  (!a b r. uc_combining (LIMax a b) r = if r = LZero then LIMax a b else LMax (LIMax a b) r) /\
  (!n r. uc_combining (LParam n) r = if r = LZero then LParam n else LMax (LParam n) r)`;;
let UC_SIMPLIFY_IMAX = new_definition
 `uc_simplify_imax l r = if l = LZero \/ l = LSucc LZero then r else
    match r with LZero -> LZero | LSucc s -> uc_combining l r | _ -> LIMax l r`;;
let UC_SIMPLIFY = new_recursive_definition level_RECURSION
 `(uc_simplify LZero = LZero) /\
  (!l. uc_simplify (LSucc l) = LSucc (uc_simplify l)) /\
  (!a b. uc_simplify (LMax a b) = uc_combining (uc_simplify a) (uc_simplify b)) /\
  (!a b. uc_simplify (LIMax a b) = uc_simplify_imax (uc_simplify a) (uc_simplify b)) /\
  (!n. uc_simplify (LParam n) = LParam n)`;;
let UC_AND = new_definition `uc_and first second = if first = SOME T then second 0 else first`;;
let UC_OR = new_definition `uc_or first second = if first = SOME F then second 0 else first`;;
let UC_BYCASES = new_definition
 `uc_byCases go p l r pos neg =
   uc_and (go (uc_simplify (uc_subst [p] [LZero] l)) (uc_simplify (uc_subst [p] [LZero] r)) pos neg)
    (\unit. go (uc_simplify (uc_subst [p] [LSucc (LParam p)] l))
      (uc_simplify (uc_subst [p] [LSucc (LParam p)] r)) pos neg)`;;
let UC_IMAXRULES = new_definition
 `uc_imaxRules go l r pos neg = match l with
   | LIMax a (LParam p) -> uc_byCases go p l r pos neg
   | _ -> match r with
     | LIMax a (LParam p) -> uc_byCases go p l r pos neg
     | _ -> match l with
       | LIMax a (LIMax x y) -> go (LMax (LIMax a y) (LIMax x y)) r pos neg
       | LIMax a (LMax x y) -> go (uc_simplify (LMax (LIMax a x) (LIMax a y))) r pos neg
       | _ -> match r with
         | LIMax x (LIMax j k) -> go l (LMax (LIMax x k) (LIMax j k)) pos neg
         | LIMax x (LMax j k) -> go l (uc_simplify (LMax (LIMax x j) (LIMax x k))) pos neg
         | _ -> NONE`;;
let UC_REST = new_definition
 `uc_rest go l r pos neg = match l with
   | LParam a -> (match r with
      | LParam b -> SOME (a = b /\ neg <= pos)
      | LZero -> SOME F
      | LSucc s -> go l s (SUC pos) neg
      | LMax x y -> uc_or (go l x pos neg) (\unit. go l y pos neg)
      | _ -> uc_imaxRules go l r pos neg)
   | LZero -> (match r with
      | LParam b -> SOME (neg <= pos)
      | LSucc s -> go l s (SUC pos) neg
      | LMax x y -> uc_or (go l x pos neg) (\unit. go l y pos neg)
      | _ -> uc_imaxRules go l r pos neg)
   | LSucc s -> go s r pos (SUC neg)
   | LMax a b -> (match r with
      | LSucc s -> go l s (SUC pos) neg
      | _ -> uc_and (go a r pos neg) (\unit. go b r pos neg))
   | LIMax a b -> (match r with
      | LSucc s -> go l s (SUC pos) neg
      | LIMax x y -> if a = x /\ b = y /\ neg <= pos then SOME T else uc_imaxRules go l r pos neg
      | _ -> uc_imaxRules go l r pos neg)`;;
let UC_LEQCORE = new_recursive_definition num_RECURSION
 `(!l r pos neg. uc_leqCore 0 l r pos neg = NONE) /\
  (!fuel l r pos neg. uc_leqCore (SUC fuel) l r pos neg =
    if l = LZero /\ neg <= pos then SOME T
    else if r = LZero /\ pos < neg then SOME F
    else uc_rest (uc_leqCore fuel) l r pos neg)`;;
let UC_LEQ = new_definition `uc_leq l r = uc_leqCore 10000 (uc_simplify l) (uc_simplify r) 0 0`;;
let UC_EQUIV = new_definition `uc_equiv l r = if l = r then SOME T
  else if uc_simplify l = uc_simplify r then SOME T else uc_and (uc_leq l r) (\unit. uc_leq r l)`;;
let UC_EQUIVLIST_HEAD = new_recursive_definition list_RECURSION
 `(!u rest. uc_equivList_head [] u rest = SOME F) /\
  (!v vs u rest. uc_equivList_head (CONS v vs) u rest = uc_and (uc_equiv u v) (\unit. rest vs))`;;
let UC_EQUIVLIST = new_recursive_definition list_RECURSION
 `(!vs. uc_equivList [] vs = if vs = [] then SOME T else SOME F) /\
  (!u us vs. uc_equivList (CONS u us) vs = uc_equivList_head vs u (uc_equivList us))`;;
let UC_LEQSEM = new_definition `uc_leqSem l r pos neg <=> !phi. Level_eval phi l + neg <= Level_eval phi r + pos`;;
let UC_GOSOUND = new_definition `uc_goSound go <=> !l r pos neg. go l r pos neg = SOME T ==> uc_leqSem l r pos neg`;;
let () = Printf.printf "[UNIVERSE COMPARE] normalization\n%!";;
let () = Printf.printf "[UC PROOF] UC_EVAL_SUBST\n%!";;
let UC_EVAL_SUBST = prove
 (`!l phi ks vs. Level_eval phi (uc_subst ks vs l) = Level_eval (\n. Level_eval phi (uc_subst_go ks vs n)) l`,
  MATCH_MP_TAC level_INDUCT THEN ASM_SIMP_TAC[UC_SUBST; LEVEL_EVAL]);;
let () = Printf.printf "[UNIVERSE COMPARE] UC_MAX_SUC\n%!";;
let () = Printf.printf "[UC PROOF] UC_MAX_SUC\n%!";;
let UC_MAX_SUC = prove
 (`!a b. MAX (SUC a) (SUC b) = SUC (MAX a b)`,
  REWRITE_TAC[MAX; LE_SUC] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[UNIVERSE COMPARE] UC_EVAL_COMBINING\n%!";;
let () = Printf.printf "[UC PROOF] UC_EVAL_COMBINING\n%!";;
let UC_EVAL_COMBINING = prove
 (`!l phi r. Level_eval phi (uc_combining l r) = MAX (Level_eval phi l) (Level_eval phi r)`,
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[UC_COMBINING; LEVEL_EVAL] THENL
   [REWRITE_TAC[MAX; LE_0];
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `r:klevel` (cases "klevel")) THEN
    ASM_SIMP_TAC[LEVEL_EVAL; UC_MAX_SUC; distinctness "klevel"] THEN REWRITE_TAC[MAX; LE_0; LE];
    DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LEVEL_EVAL; MAX; LE; LE_0];
    DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LEVEL_EVAL; MAX; LE; LE_0];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[LEVEL_EVAL; MAX; LE; LE_0]] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[UC PROOF] UC_IMAX_ZERO_LEFT\n%!";;
let UC_IMAX_ZERO_LEFT = prove
 (`!n. imax_nat 0 n = n`,
  GEN_TAC THEN REWRITE_TAC[imax_nat; MAX; LE_0] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[UC PROOF] UC_IMAX_ONE_LEFT\n%!";;
let UC_IMAX_ONE_LEFT = prove
 (`!n. imax_nat 1 n = n`,
  GEN_TAC THEN REWRITE_TAC[imax_nat; MAX] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ONE; LT_NZ; LE_SUC_LT]);;
let () = Printf.printf "[UC PROOF] UC_EVAL_SIMPLIFY_IMAX\n%!";;
let UC_EVAL_SIMPLIFY_IMAX = prove
 (`!l r phi. Level_eval phi (uc_simplify_imax l r) = imax_nat (Level_eval phi l) (Level_eval phi r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UC_SIMPLIFY_IMAX] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[LEVEL_EVAL; UC_IMAX_ZERO_LEFT; GSYM ONE; UC_IMAX_ONE_LEFT];
    STRUCT_CASES_TAC (ISPEC `r:klevel` (cases "klevel")) THEN
    REWRITE_TAC[LEVEL_EVAL; UC_EVAL_COMBINING; imax_nat; NOT_SUC]]);;
let () = Printf.printf "[UC PROOF] UC_EVAL_SIMPLIFY\n%!";;
let UC_EVAL_SIMPLIFY = prove
 (`!l phi. Level_eval phi (uc_simplify l) = Level_eval phi l`,
  MATCH_MP_TAC level_INDUCT THEN ASM_SIMP_TAC[UC_SIMPLIFY; LEVEL_EVAL; UC_EVAL_COMBINING; UC_EVAL_SIMPLIFY_IMAX]);;
let () = Printf.printf "[UC PROOF] UC_AND_TRUE\n%!";;
let UC_AND_TRUE = prove
 (`!first second. uc_and first second = SOME T ==> first = SOME T /\ second 0 = SOME T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UC_AND] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[UC PROOF] UC_OR_TRUE\n%!";;
let UC_OR_TRUE = prove
 (`!first second. uc_or first second = SOME T ==> first = SOME T \/ second 0 = SOME T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UC_OR] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;
let UC_OVERRIDE = new_definition `uc_override phi p value n = if p = n then value else phi n`;;
let () = Printf.printf "[UC PROOF] UC_SUBST_ZERO_EVAL\n%!";;
let UC_SUBST_ZERO_EVAL = prove
 (`!l phi p. phi p = 0 ==> Level_eval phi (uc_simplify (uc_subst [p] [LZero] l)) = Level_eval phi l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UC_EVAL_SIMPLIFY; UC_EVAL_SUBST] THEN
  SUBGOAL_THEN `(\n. Level_eval phi (uc_subst_go [p] [LZero] n)) = phi` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; UC_SUBST_GO; UC_SUBST_HEAD] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[LEVEL_EVAL] THEN ASM_MESON_TAC[]; REFL_TAC]);;
let () = Printf.printf "[UC PROOF] UC_SUBST_SUCC_EVAL\n%!";;
let UC_SUBST_SUCC_EVAL = prove
 (`!l phi p k. phi p = SUC k ==>
   Level_eval (uc_override phi p k) (uc_simplify (uc_subst [p] [LSucc (LParam p)] l)) = Level_eval phi l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UC_EVAL_SIMPLIFY; UC_EVAL_SUBST] THEN
  SUBGOAL_THEN `(\n. Level_eval (uc_override phi p k) (uc_subst_go [p] [LSucc (LParam p)] n)) = phi` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; UC_SUBST_GO; UC_SUBST_HEAD] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[LEVEL_EVAL; UC_OVERRIDE] THEN ASM_MESON_TAC[]; REFL_TAC]);;
let () = Printf.printf "[UC PROOF] UC_BYCASES_SOUND\n%!";;
let UC_BYCASES_SOUND = prove
 (`!go. uc_goSound go ==> !p l r pos neg. uc_byCases go p l r pos neg = SOME T ==> uc_leqSem l r pos neg`,
  GEN_TAC THEN REWRITE_TAC[UC_GOSOUND] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[UC_BYCASES] THEN
  DISCH_THEN(MP_TAC o MATCH_MP UC_AND_TRUE) THEN BETA_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[UC_LEQSEM] THEN X_GEN_TAC `phi:kname->num` THEN ASM_CASES_TAC `(phi:kname->num) p = 0` THENL
   [SUBGOAL_THEN `uc_leqSem (uc_simplify (uc_subst [p] [LZero] l)) (uc_simplify (uc_subst [p] [LZero] r)) pos neg` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[UC_LEQSEM] THEN DISCH_THEN(MP_TAC o SPEC `phi:kname->num`) THEN ASM_SIMP_TAC[UC_SUBST_ZERO_EVAL]];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (MESON[num_CASES] `~(n = 0) ==> ?k. n = SUC k`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    SUBGOAL_THEN `uc_leqSem (uc_simplify (uc_subst [p] [LSucc (LParam p)] l)) (uc_simplify (uc_subst [p] [LSucc (LParam p)] r)) pos neg` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[UC_LEQSEM] THEN DISCH_THEN(MP_TAC o SPEC `uc_override (phi:kname->num) p k`) THEN ASM_SIMP_TAC[UC_SUBST_SUCC_EVAL]]]);;
let UC_MAX_LE = prove
 (`!a b c. MAX a b <= c <=> a <= c /\ b <= c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_MESON_TAC[LE_TRANS; LE_CASES]);;
let UC_LE_MAX = prove
 (`!a b c. a <= MAX b c <=> a <= b \/ a <= c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_MESON_TAC[LE_TRANS; LE_CASES]);;
let UC_MAX_ABSORB = prove
 (`!a x y. MAX a (MAX x y) = MAX (MAX a y) (MAX x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN
  REWRITE_TAC[UC_MAX_LE; UC_LE_MAX; LE_REFL] THEN MESON_TAC[]);;
let UC_MAX_DISTRIB = prove
 (`!a x y. MAX a (MAX x y) = MAX (MAX a x) (MAX a y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN
  REWRITE_TAC[UC_MAX_LE; UC_LE_MAX; LE_REFL] THEN MESON_TAC[]);;
let () = Printf.printf "[UC PROOF] UC_IMAX_NESTED\n%!";;
let UC_IMAX_NESTED = prove
 (`!a x y. imax_nat a (imax_nat x y) = MAX (imax_nat a y) (imax_nat x y)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `y = 0` THENL
   [ASM_REWRITE_TAC[imax_nat; MAX; LE_0];
    SUBGOAL_THEN `~(MAX x y = 0)` ASSUME_TAC THENL [ASM_REWRITE_TAC[LEVEL_MAX_ZERO]; ALL_TAC] THEN
    ASM_REWRITE_TAC[imax_nat] THEN MATCH_ACCEPT_TAC UC_MAX_ABSORB]);;
let UC_MAX_ZERO_RIGHT = prove
 (`!n. MAX n 0 = n`,
  GEN_TAC THEN REWRITE_TAC[MAX; LE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let UC_MAX_ZERO_LEFT = prove (`!n. MAX 0 n = n`, REWRITE_TAC[MAX; LE_0]);;
let () = Printf.printf "[UC PROOF] UC_IMAX_DISTRIB\n%!";;
let UC_IMAX_DISTRIB = prove
 (`!a x y. imax_nat a (MAX x y) = MAX (imax_nat a x) (imax_nat a y)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `x = 0` THEN ASM_CASES_TAC `y = 0` THEN
  ASM_REWRITE_TAC[imax_nat; LEVEL_MAX_ZERO; UC_MAX_ZERO_LEFT; UC_MAX_ZERO_RIGHT] THEN
  MATCH_ACCEPT_TAC UC_MAX_DISTRIB);;
let UC_IMAX_LEFT_NEST = prove
 (`!a x y r p n. uc_leqSem (LMax (LIMax a y) (LIMax x y)) r p n ==> uc_leqSem (LIMax a (LIMax x y)) r p n`,
  REWRITE_TAC[UC_LEQSEM; LEVEL_EVAL; UC_IMAX_NESTED]);;
let UC_IMAX_LEFT_MAX = prove
 (`!a x y r p n. uc_leqSem (uc_simplify (LMax (LIMax a x) (LIMax a y))) r p n ==> uc_leqSem (LIMax a (LMax x y)) r p n`,
  REWRITE_TAC[UC_LEQSEM; UC_EVAL_SIMPLIFY; LEVEL_EVAL; UC_IMAX_DISTRIB]);;
let UC_IMAX_RIGHT_NEST = prove
 (`!l x j k p n. uc_leqSem l (LMax (LIMax x k) (LIMax j k)) p n ==> uc_leqSem l (LIMax x (LIMax j k)) p n`,
  REWRITE_TAC[UC_LEQSEM; LEVEL_EVAL; UC_IMAX_NESTED]);;
let UC_IMAX_RIGHT_MAX = prove
 (`!l x j k p n. uc_leqSem l (uc_simplify (LMax (LIMax x j) (LIMax x k))) p n ==> uc_leqSem l (LIMax x (LMax j k)) p n`,
  REWRITE_TAC[UC_LEQSEM; UC_EVAL_SIMPLIFY; LEVEL_EVAL; UC_IMAX_DISTRIB]);;
let uc_level_cases tm = STRUCT_CASES_TAC (ISPEC tm (cases "klevel"));;
let uc_imax_children_tac (asl,w as g) =
  let call = find_term (fun t -> let h,args = strip_comb t in
    is_const h && fst(dest_const h) = "uc_imaxRules" && List.length args = 5) w in
  let args = snd(strip_comb call) in
  let child t = let h,args = strip_comb t in
    if is_const h && fst(dest_const h) = "LIMax" then List.nth args 1 else failwith "not imax" in
  let children = setify (mapfilter child [List.nth args 1; List.nth args 2]) in
  MAP_EVERY uc_level_cases children (asl,w);;
let () = Printf.printf "[UC PROOF] UC_IMAXRULES_SOUND\n%!";;
let UC_IMAXRULES_SOUND = prove
 (`!go. uc_goSound go ==> !l r pos neg. uc_imaxRules go l r pos neg = SOME T ==> uc_leqSem l r pos neg`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  uc_level_cases `l:klevel` THEN uc_level_cases `r:klevel` THEN uc_imax_children_tac THEN
  REWRITE_TAC[UC_IMAXRULES; PAIR_EQ; distinctness "klevel"; injectivity "klevel"; distinctness "option"] THEN
  ASM_MESON_TAC[UC_BYCASES_SOUND; UC_GOSOUND; UC_IMAX_LEFT_NEST; UC_IMAX_LEFT_MAX; UC_IMAX_RIGHT_NEST; UC_IMAX_RIGHT_MAX]);;
let () = Printf.printf "[UC PROOF] UC_LEQSEM_ZERO\n%!";;
let UC_LEQSEM_ZERO = prove
 (`!r pos neg. neg <= pos ==> uc_leqSem LZero r pos neg`,
  REWRITE_TAC[UC_LEQSEM; LEVEL_EVAL; ADD_CLAUSES] THEN MESON_TAC[LE_TRANS; LE_ADDR]);;
let () = Printf.printf "[UC PROOF] UC_LEQSEM_REFL\n%!";;
let UC_LEQSEM_REFL = prove
 (`!l pos neg. neg <= pos ==> uc_leqSem l l pos neg`,
  SIMP_TAC[UC_LEQSEM; LE_ADD_LCANCEL]);;
let () = Printf.printf "[UC PROOF] UC_LEQSEM_SUCC_LEFT\n%!";;
let UC_LEQSEM_SUCC_LEFT = prove
 (`!l r pos neg. uc_leqSem l r pos (SUC neg) ==> uc_leqSem (LSucc l) r pos neg`,
  REWRITE_TAC[UC_LEQSEM; LEVEL_EVAL; ADD_CLAUSES]);;
let () = Printf.printf "[UC PROOF] UC_LEQSEM_SUCC_RIGHT\n%!";;
let UC_LEQSEM_SUCC_RIGHT = prove
 (`!l r pos neg. uc_leqSem l r (SUC pos) neg ==> uc_leqSem l (LSucc r) pos neg`,
  REWRITE_TAC[UC_LEQSEM; LEVEL_EVAL; ADD_CLAUSES]);;
let () = Printf.printf "[UC PROOF] UC_LEQSEM_MAX_LEFT\n%!";;
let UC_LEQSEM_MAX_LEFT = prove
 (`!a b r pos neg. uc_leqSem a r pos neg /\ uc_leqSem b r pos neg ==> uc_leqSem (LMax a b) r pos neg`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UC_LEQSEM; LEVEL_EVAL; MAX] THEN STRIP_TAC THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[UC PROOF] UC_LEQSEM_MAX_RIGHT\n%!";;
let UC_LEQSEM_MAX_RIGHT = prove
 (`!l a b pos neg. uc_leqSem l a pos neg \/ uc_leqSem l b pos neg ==> uc_leqSem l (LMax a b) pos neg`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UC_LEQSEM; LEVEL_EVAL; MAX] THEN STRIP_TAC THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_TRANS; LE_ADD2; LE_REFL; LE_CASES]);;
let () = Printf.printf "[UC PROOF] UC_REST_SOUND\n%!";;
let UC_REST_SOUND = prove
 (`!go. uc_goSound go ==> !l r pos neg. uc_rest go l r pos neg = SOME T ==> uc_leqSem l r pos neg`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN uc_level_cases `l:klevel` THEN uc_level_cases `r:klevel` THEN
  REWRITE_TAC[UC_REST; PAIR_EQ; injectivity "option"; distinctness "option"; distinctness "klevel"; injectivity "klevel"] THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[UC_IMAXRULES_SOUND; UC_GOSOUND; UC_AND_TRUE; UC_OR_TRUE;
    UC_LEQSEM_ZERO; UC_LEQSEM_REFL; UC_LEQSEM_SUCC_LEFT; UC_LEQSEM_SUCC_RIGHT; UC_LEQSEM_MAX_LEFT; UC_LEQSEM_MAX_RIGHT]);;
let () = Printf.printf "[UC PROOF] UC_LEQCORE_SOUND\n%!";;
let UC_LEQCORE_SOUND = prove
 (`!fuel. uc_goSound (uc_leqCore fuel)`,
  INDUCT_TAC THEN REWRITE_TAC[UC_GOSOUND; UC_LEQCORE; distinctness "option"] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[UC_LEQSEM_ZERO; UC_REST_SOUND; UC_GOSOUND]);;
let () = Printf.printf "[UC PROOF] UC_LEQ_SOUND\n%!";;
let UC_LEQ_SOUND = prove
 (`!l r. uc_leq l r = SOME T ==> !phi. Level_eval phi l <= Level_eval phi r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UC_LEQ] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[UC_GOSOUND] (SPEC `10000` UC_LEQCORE_SOUND)) THEN
  DISCH_THEN(MP_TAC o SPECL [`uc_simplify l`; `uc_simplify r`; `0`; `0`]) THEN
  ASM_REWRITE_TAC[UC_LEQSEM; UC_EVAL_SIMPLIFY; ADD_CLAUSES]);;
let () = Printf.printf "[UC PROOF] UC_EQUIV_SOUND\n%!";;
let UC_EQUIV_SOUND = prove
 (`!l r. uc_equiv l r = SOME T ==> !phi. Level_eval phi l = Level_eval phi r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UC_EQUIV] THEN REPEAT COND_CASES_TAC THEN
  ASM_MESON_TAC[UC_EVAL_SIMPLIFY; UC_AND_TRUE; UC_LEQ_SOUND; LE_ANTISYM]);;
let () = Printf.printf "[UC PROOF] UC_EQUIVLIST_SOUND\n%!";;
let UC_EQUIVLIST_SOUND = prove
 (`!ls rs. uc_equivList ls rs = SOME T ==> !phi. MAP (Level_eval phi) ls = MAP (Level_eval phi) rs`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[UC_EQUIVLIST] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[injectivity "option"];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `rs:klevel list` list_CASES) THEN
    REWRITE_TAC[UC_EQUIVLIST; UC_EQUIVLIST_HEAD; NOT_CONS_NIL; injectivity "option"] THEN
    DISCH_THEN(MP_TAC o MATCH_MP UC_AND_TRUE) THEN BETA_TAC THEN STRIP_TAC THEN
    GEN_TAC THEN REWRITE_TAC[MAP; injectivity "list"] THEN ASM_MESON_TAC[UC_EQUIV_SOUND]]);;
let () = Printf.printf "[UC PROOF] UC_LEGACY_SUBSTFN_MAP\n%!";;
let UC_LEGACY_SUBSTFN_MAP = prove
 (`!ks us vs phi n. MAP (Level_eval phi) us = MAP (Level_eval phi) vs ==>
    Level_substFn phi ks us n = Level_substFn phi ks vs n`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `us:klevel list` list_CASES) THEN
    STRUCT_CASES_TAC(ISPEC `vs:klevel list` list_CASES) THEN
    REWRITE_TAC[MAP; injectivity "list"; distinctness "list"; LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD] THEN
    STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LEVEL_SUBSTFN]) THEN ASM_MESON_TAC[]]);;
let () = Printf.printf "[UC PROOF] UC_EQUIVLIST_SUBSTFN\n%!";;
let UC_EQUIVLIST_SUBSTFN = prove
 (`!us vs ks phi n. uc_equivList us vs = SOME T ==> Level_substFn phi ks us n = Level_substFn phi ks vs n`,
  MESON_TAC[UC_EQUIVLIST_SOUND; UC_LEGACY_SUBSTFN_MAP]);;
(* The signed pair is a representation only: changing both offsets without
   changing their difference preserves the entire option-valued result. *)
let UC_OFFSETS_LE = prove
 (`!p n p' n'. p + n' = p' + n ==> (n <= p <=> n' <= p')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`n:num`; `p:num`; `n':num`] LE_ADD_RCANCEL) THEN
  MP_TAC(ISPECL [`n':num`; `p':num`; `n:num`] LE_ADD_RCANCEL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[ADD_SYM]);;
let UC_OFFSETS_LT = prove
 (`!p n p' n'. p + n' = p' + n ==> (p < n <=> p' < n')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `n':num`] LT_ADD_RCANCEL) THEN
  MP_TAC(ISPECL [`p':num`; `n':num`; `n:num`] LT_ADD_RCANCEL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[ADD_SYM]);;
let UC_GOOFFSET = new_definition
 `uc_goOffset (go:klevel->klevel->num->num->bool option) <=> !l r pos neg pos' neg'. pos + neg' = pos' + neg ==> go l r pos neg = go l r pos' neg'`;;
let () = Printf.printf "[UC PROOF] UC_BYCASES_OFFSET\n%!";;
let UC_BYCASES_OFFSET = prove
 (`!go. uc_goOffset go ==> !p l r pos neg pos' neg'. pos + neg' = pos' + neg ==>
   uc_byCases go p l r pos neg = uc_byCases go p l r pos' neg'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a b. (go:klevel->klevel->num->num->bool option) a b pos neg = go a b pos' neg'` ASSUME_TAC THENL
   [ASM_MESON_TAC[UC_GOOFFSET]; REWRITE_TAC[UC_BYCASES; UC_AND] THEN ASM_SIMP_TAC[]]);;
let () = Printf.printf "[UC PROOF] UC_IMAXRULES_OFFSET\n%!";;
let UC_IMAXRULES_OFFSET = prove
 (`!go. uc_goOffset go ==> !l r pos neg pos' neg'. pos + neg' = pos' + neg ==>
   uc_imaxRules go l r pos neg = uc_imaxRules go l r pos' neg'`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  uc_level_cases `l:klevel` THEN uc_level_cases `r:klevel` THEN uc_imax_children_tac THEN
  REWRITE_TAC[UC_IMAXRULES] THEN ASM_MESON_TAC[UC_GOOFFSET; UC_BYCASES_OFFSET]);;
let () = Printf.printf "[UC PROOF] UC_REST_OFFSET\n%!";;
let UC_REST_OFFSET = prove
 (`!go. uc_goOffset go ==> !l r pos neg pos' neg'. pos + neg' = pos' + neg ==>
   uc_rest go l r pos neg = uc_rest go l r pos' neg'`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(neg <= pos) = (neg' <= pos')` ASSUME_TAC THENL [ASM_MESON_TAC[UC_OFFSETS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (go:klevel->klevel->num->num->bool option) a b pos neg = go a b pos' neg'` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC (ISPECL [`a:klevel`; `b:klevel`; `pos:num`; `neg:num`; `pos':num`; `neg':num`]
     (REWRITE_RULE[UC_GOOFFSET] (ASSUME `uc_goOffset go`))) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (go:klevel->klevel->num->num->bool option) a b pos (SUC neg) = go a b pos' (SUC neg')` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC (ISPECL [`a:klevel`; `b:klevel`; `pos:num`; `SUC neg`; `pos':num`; `SUC neg'`]
     (REWRITE_RULE[UC_GOOFFSET] (ASSUME `uc_goOffset go`))) THEN ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (go:klevel->klevel->num->num->bool option) a b (SUC pos) neg = go a b (SUC pos') neg'` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC (ISPECL [`a:klevel`; `b:klevel`; `SUC pos`; `neg:num`; `SUC pos'`; `neg':num`]
     (REWRITE_RULE[UC_GOOFFSET] (ASSUME `uc_goOffset go`))) THEN ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. uc_imaxRules (go:klevel->klevel->num->num->bool option) a b pos neg = uc_imaxRules go a b pos' neg'` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC (ISPECL [`a:klevel`; `b:klevel`; `pos:num`; `neg:num`; `pos':num`; `neg':num`]
     (MATCH_MP (ISPEC `go:klevel->klevel->num->num->bool option` UC_IMAXRULES_OFFSET) (ASSUME `uc_goOffset go`))) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  uc_level_cases `l:klevel` THEN uc_level_cases `r:klevel` THEN
  REWRITE_TAC[UC_REST] THEN ASM_SIMP_TAC[UC_AND; UC_OR]);;
let () = Printf.printf "[UC PROOF] UC_LEQCORE_OFFSET\n%!";;
let UC_LEQCORE_OFFSET = prove
 (`!fuel. uc_goOffset (uc_leqCore fuel)`,
  INDUCT_TAC THENL [REWRITE_TAC[UC_GOOFFSET; UC_LEQCORE]; ALL_TAC] THEN
  REWRITE_TAC[UC_GOOFFSET] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(neg <= pos) = (neg' <= pos') /\ (pos < neg) = (pos' < neg')` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[UC_OFFSETS_LE; UC_OFFSETS_LT]; ALL_TAC] THEN
  REWRITE_TAC[UC_LEQCORE] THEN ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN
  ASM_MESON_TAC[UC_REST_OFFSET]);;
let UC_COMBINING_ZERO = prove
 (`!l r. uc_combining l r = LZero <=> l = LZero /\ r = LZero`,
  REPEAT GEN_TAC THEN uc_level_cases `l:klevel` THEN uc_level_cases `r:klevel` THEN
  REWRITE_TAC[UC_COMBINING; distinctness "klevel"]);;
let UC_SIMPLIFY_IMAX_ZERO = prove
 (`!l r. uc_simplify_imax l r = LZero <=> r = LZero`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UC_SIMPLIFY_IMAX] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  uc_level_cases `r:klevel` THEN REWRITE_TAC[UC_COMBINING_ZERO; distinctness "klevel"]);;
let UC_SIMPLIFY_ZERO_IFF = prove
 (`!l. uc_simplify l = LZero <=> Level_eval (\n:kname. 1) l = 0`,
  MATCH_MP_TAC level_INDUCT THEN
  ASM_SIMP_TAC[UC_SIMPLIFY; UC_COMBINING_ZERO; UC_SIMPLIFY_IMAX_ZERO; LEVEL_EVAL;
    LEVEL_MAX_ZERO; LEVEL_IMAX_ZERO; distinctness "klevel"; NOT_SUC; ARITH_EQ]);;
let UC_EQUIV_ZERO_IFF = prove
 (`!l. uc_equiv l LZero = SOME T <=> uc_simplify l = LZero`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[UC_SIMPLIFY_ZERO_IFF] THEN
    MP_TAC(ISPECL [`l:klevel`; `LZero`] UC_EQUIV_SOUND) THEN ASM_SIMP_TAC[LEVEL_EVAL];
    REWRITE_TAC[UC_EQUIV; UC_SIMPLIFY] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;
let UC_LEGACY_ZERO_EXACT = prove
 (`!l. Level_isEquiv l LZero <=> uc_equiv l LZero = SOME T`,
  REWRITE_TAC[LEVEL_ISEQUIV; LEVEL_SIMPLIFY; LEVEL_SIMPLIFY_ZERO_IFF; UC_EQUIV_ZERO_IFF; UC_SIMPLIFY_ZERO_IFF] THEN
  MESON_TAC[LEVEL_EVAL]);;

let level_comparison_theorems = [
  "UC_EVAL_SUBST",UC_EVAL_SUBST;
  "UC_MAX_SUC",UC_MAX_SUC;
  "UC_EVAL_COMBINING",UC_EVAL_COMBINING;
  "UC_IMAX_ZERO_LEFT",UC_IMAX_ZERO_LEFT;
  "UC_IMAX_ONE_LEFT",UC_IMAX_ONE_LEFT;
  "UC_EVAL_SIMPLIFY_IMAX",UC_EVAL_SIMPLIFY_IMAX;
  "UC_EVAL_SIMPLIFY",UC_EVAL_SIMPLIFY;
  "UC_AND_TRUE",UC_AND_TRUE;
  "UC_OR_TRUE",UC_OR_TRUE;
  "UC_SUBST_ZERO_EVAL",UC_SUBST_ZERO_EVAL;
  "UC_SUBST_SUCC_EVAL",UC_SUBST_SUCC_EVAL;
  "UC_BYCASES_SOUND",UC_BYCASES_SOUND;
  "UC_MAX_LE",UC_MAX_LE;
  "UC_LE_MAX",UC_LE_MAX;
  "UC_MAX_ABSORB",UC_MAX_ABSORB;
  "UC_MAX_DISTRIB",UC_MAX_DISTRIB;
  "UC_IMAX_NESTED",UC_IMAX_NESTED;
  "UC_MAX_ZERO_RIGHT",UC_MAX_ZERO_RIGHT;
  "UC_MAX_ZERO_LEFT",UC_MAX_ZERO_LEFT;
  "UC_IMAX_DISTRIB",UC_IMAX_DISTRIB;
  "UC_IMAX_LEFT_NEST",UC_IMAX_LEFT_NEST;
  "UC_IMAX_LEFT_MAX",UC_IMAX_LEFT_MAX;
  "UC_IMAX_RIGHT_NEST",UC_IMAX_RIGHT_NEST;
  "UC_IMAX_RIGHT_MAX",UC_IMAX_RIGHT_MAX;
  "UC_IMAXRULES_SOUND",UC_IMAXRULES_SOUND;
  "UC_LEQSEM_ZERO",UC_LEQSEM_ZERO;
  "UC_LEQSEM_REFL",UC_LEQSEM_REFL;
  "UC_LEQSEM_SUCC_LEFT",UC_LEQSEM_SUCC_LEFT;
  "UC_LEQSEM_SUCC_RIGHT",UC_LEQSEM_SUCC_RIGHT;
  "UC_LEQSEM_MAX_LEFT",UC_LEQSEM_MAX_LEFT;
  "UC_LEQSEM_MAX_RIGHT",UC_LEQSEM_MAX_RIGHT;
  "UC_REST_SOUND",UC_REST_SOUND;
  "UC_LEQCORE_SOUND",UC_LEQCORE_SOUND;
  "UC_LEQ_SOUND",UC_LEQ_SOUND;
  "UC_EQUIV_SOUND",UC_EQUIV_SOUND;
  "UC_EQUIVLIST_SOUND",UC_EQUIVLIST_SOUND;
  "UC_LEGACY_SUBSTFN_MAP",UC_LEGACY_SUBSTFN_MAP;
  "UC_EQUIVLIST_SUBSTFN",UC_EQUIVLIST_SUBSTFN;
  "UC_OFFSETS_LE",UC_OFFSETS_LE;
  "UC_OFFSETS_LT",UC_OFFSETS_LT;
  "UC_BYCASES_OFFSET",UC_BYCASES_OFFSET;
  "UC_IMAXRULES_OFFSET",UC_IMAXRULES_OFFSET;
  "UC_REST_OFFSET",UC_REST_OFFSET;
  "UC_LEQCORE_OFFSET",UC_LEQCORE_OFFSET;
  "UC_COMBINING_ZERO",UC_COMBINING_ZERO;
  "UC_SIMPLIFY_IMAX_ZERO",UC_SIMPLIFY_IMAX_ZERO;
  "UC_SIMPLIFY_ZERO_IFF",UC_SIMPLIFY_ZERO_IFF;
  "UC_EQUIV_ZERO_IFF",UC_EQUIV_ZERO_IFF;
  "UC_LEGACY_ZERO_EXACT",UC_LEGACY_ZERO_EXACT;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[UNIVERSE COMPARE VERIFIED] %s\n%!" name) level_comparison_theorems;;
