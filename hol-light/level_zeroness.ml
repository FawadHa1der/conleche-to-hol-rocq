(* Exact PropWhen operations. NONE is never, SOME ps is ifAllZero ps, matching
   the representation already carried by inductive capability metadata. *)
open Con_leche;;
open Level_compare;;
let UC_PW_HOLDS = new_recursive_definition option_RECURSION
 `(uc_pwHolds phi NONE <=> F) /\ (!ps. uc_pwHolds phi (SOME ps) <=> ALL (\p:kname. phi p = 0) ps)`;;
let UC_PW_INTER = new_definition
 `uc_pwInter (p:(kname list) option) q = match p,q with SOME ps,SOME qs -> SOME (APPEND ps qs) | _ -> NONE`;;
let UC_PW_BIND_LIST = new_recursive_definition list_RECURSION
 `(!f:kname->(kname list) option. uc_pwBindList f [] = SOME []) /\ (!p ps f. uc_pwBindList f (CONS p ps) = uc_pwInter (f p) (uc_pwBindList f ps))`;;
let UC_PW_BIND = new_recursive_definition option_RECURSION
 `(uc_pwBind f NONE = NONE) /\ (!ps. uc_pwBind f (SOME ps) = uc_pwBindList f ps)`;;
let UC_ZERONESS = new_recursive_definition level_RECURSION
 `(uc_zeroness LZero = SOME []) /\ (!l. uc_zeroness (LSucc l) = NONE) /\
  (!a b. uc_zeroness (LMax a b) = uc_pwInter (uc_zeroness a) (uc_zeroness b)) /\
  (!a b. uc_zeroness (LIMax a b) = uc_zeroness b) /\ (!p. uc_zeroness (LParam p) = SOME [p])`;;
let UC_SUBST_PW = new_definition
 `uc_substPW ks vs pw = uc_pwBind (\p. uc_zeroness (uc_subst_go ks vs p)) pw`;;
let UC_PW_PARAMS_DEFINED = new_recursive_definition option_RECURSION
 `(uc_pwParamsDefined params NONE <=> T) /\ (!ps. uc_pwParamsDefined params (SOME ps) <=> ALL (\p. MEM p params) ps)`;;
let UC_NONZERO = new_recursive_definition level_RECURSION
 `(uc_nonzero LZero <=> F) /\ (!l. uc_nonzero (LSucc l) <=> T) /\
  (!a b. uc_nonzero (LMax a b) <=> uc_nonzero a \/ uc_nonzero b) /\
  (!a b. uc_nonzero (LIMax a b) <=> uc_nonzero b) /\ (!p. uc_nonzero (LParam p) <=> F)`;;
let UC_PW_HOLDS_INTER = prove
 (`!phi p q. uc_pwHolds phi (uc_pwInter p q) <=> uc_pwHolds phi p /\ uc_pwHolds phi q`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `p:(kname list) option` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `q:(kname list) option` (cases "option")) THEN REWRITE_TAC[UC_PW_INTER; UC_PW_HOLDS; ALL_APPEND]);;
let UC_PW_INTER_ASSOC = prove
 (`!p q r:(kname list) option. uc_pwInter (uc_pwInter p q) r = uc_pwInter p (uc_pwInter q r)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `p:(kname list) option` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `q:(kname list) option` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `r:(kname list) option` (cases "option")) THEN REWRITE_TAC[UC_PW_INTER; APPEND_ASSOC]);;
let UC_PW_INTER_NIL = prove
 (`!p:(kname list) option. uc_pwInter p (SOME []) = p /\ uc_pwInter (SOME []) p = p`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `p:(kname list) option` (cases "option")) THEN REWRITE_TAC[UC_PW_INTER; APPEND_NIL; APPEND]);;
let UC_PW_BIND_LIST_HOLDS = prove
 (`!ps phi f. uc_pwHolds phi (uc_pwBindList f ps) <=> ALL (\p. uc_pwHolds phi (f p)) ps`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[UC_PW_BIND_LIST; UC_PW_HOLDS_INTER; UC_PW_HOLDS; ALL]);;
let UC_PW_BIND_LIST_APPEND = prove
 (`!ps qs f. uc_pwBindList f (APPEND ps qs) = uc_pwInter (uc_pwBindList f ps) (uc_pwBindList f qs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; UC_PW_BIND_LIST; UC_PW_INTER_NIL; UC_PW_INTER_ASSOC]);;
let UC_PW_BIND_INTER = prove
 (`!f p q. uc_pwBind f (uc_pwInter p q) = uc_pwInter (uc_pwBind f p) (uc_pwBind f q)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `p:(kname list) option` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `q:(kname list) option` (cases "option")) THEN
  REWRITE_TAC[UC_PW_INTER; UC_PW_BIND; UC_PW_BIND_LIST_APPEND] THEN
  TRY(STRUCT_CASES_TAC(ISPEC `uc_pwBindList (f:kname->(kname list)option) a` (cases "option"))) THEN REWRITE_TAC[UC_PW_INTER]);;
let UC_ZERONESS_HOLDS = prove
 (`!l phi. uc_pwHolds phi (uc_zeroness l) <=> Level_eval phi l = 0`,
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[UC_ZERONESS; UC_PW_HOLDS; UC_PW_HOLDS_INTER; LEVEL_EVAL; LEVEL_MAX_ZERO; LEVEL_IMAX_ZERO; ALL; NOT_SUC] THEN MESON_TAC[]);;
let UC_ZERONESS_SUBST = prove
 (`!l ks vs. uc_zeroness (uc_subst ks vs l) = uc_substPW ks vs (uc_zeroness l)`,
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[UC_SUBST; UC_ZERONESS; UC_SUBST_PW; UC_PW_BIND; UC_PW_BIND_LIST; UC_PW_BIND_INTER; UC_PW_INTER_NIL] THEN MESON_TAC[]);;
let UC_SUBST_PW_HOLDS = prove
 (`!pw ks vs phi. uc_pwHolds phi (uc_substPW ks vs pw) <=> uc_pwHolds (\p. Level_eval phi (uc_subst_go ks vs p)) pw`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `pw:(kname list) option` (cases "option")) THEN
  REWRITE_TAC[UC_SUBST_PW; UC_PW_BIND; UC_PW_HOLDS; UC_PW_BIND_LIST_HOLDS; UC_ZERONESS_HOLDS]);;
let UC_NONZERO_SOUND = prove
 (`!l. uc_nonzero l ==> !phi. ~(Level_eval phi l = 0)`,
  MATCH_MP_TAC level_INDUCT THEN REWRITE_TAC[UC_NONZERO; LEVEL_EVAL; LEVEL_MAX_ZERO; LEVEL_IMAX_ZERO; NOT_SUC] THEN MESON_TAC[]);;
let UC_SUBST_PW_NEVER_SOUND = prove
 (`!l ks vs. uc_substPW ks vs (uc_zeroness l) = NONE ==> !phi. ~(Level_eval phi (uc_subst ks vs l) = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM UC_ZERONESS_SUBST; GSYM UC_ZERONESS_HOLDS] THEN SIMP_TAC[UC_PW_HOLDS]);;
let level_zeroness_theorems = [
 "UC_PW_HOLDS_INTER",UC_PW_HOLDS_INTER; "UC_PW_INTER_ASSOC",UC_PW_INTER_ASSOC;
 "UC_PW_INTER_NIL",UC_PW_INTER_NIL; "UC_PW_BIND_LIST_HOLDS",UC_PW_BIND_LIST_HOLDS;
 "UC_PW_BIND_LIST_APPEND",UC_PW_BIND_LIST_APPEND; "UC_PW_BIND_INTER",UC_PW_BIND_INTER;
 "UC_ZERONESS_HOLDS",UC_ZERONESS_HOLDS; "UC_ZERONESS_SUBST",UC_ZERONESS_SUBST;
 "UC_SUBST_PW_HOLDS",UC_SUBST_PW_HOLDS; "UC_NONZERO_SOUND",UC_NONZERO_SOUND;
 "UC_SUBST_PW_NEVER_SOUND",UC_SUBST_PW_NEVER_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[LEVEL ZERONESS VERIFIED] %s\n%!" name) level_zeroness_theorems;;
