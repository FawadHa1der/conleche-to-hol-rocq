(* Exact source operations on annotated free variables. Source substitution
   does not lift replacements: its callers establish bound-variable closure. *)
open Con_leche;;
open Level_compare;;
let SOURCE_INST1 = new_recursive_definition expr_RECURSION
 `(!v k i. source_inst1 v k (EBVar i) = if i = k then v else if k < i then EBVar (i-1) else EBVar i) /\
  (!v k i ty. source_inst1 v k (EFVar i ty) = EFVar i ty) /\
  (!v k u. source_inst1 v k (ESort u) = ESort u) /\
  (!v k c us. source_inst1 v k (EConst c us) = EConst c us) /\
  (!v k f a. source_inst1 v k (EApp f a) = EApp (source_inst1 v k f) (source_inst1 v k a)) /\
  (!v k A b. source_inst1 v k (ELam A b) = ELam (source_inst1 v k A) (source_inst1 v (SUC k) b)) /\
  (!v k A B. source_inst1 v k (EForall A B) = EForall (source_inst1 v k A) (source_inst1 v (SUC k) B)) /\
  (!v k ty a b. source_inst1 v k (ELet ty a b) = ELet (source_inst1 v k ty) (source_inst1 v k a) (source_inst1 v (SUC k) b)) /\
  (!v k l. source_inst1 v k (ELit l) = ELit l) /\
  (!v k tn i sub. source_inst1 v k (EProj tn i sub) = EProj tn i (source_inst1 v k sub))`;;
let SOURCE_ABSTRACT1 = new_recursive_definition expr_RECURSION
 `(!d k i. source_abstract1 d k (EBVar i) = EBVar i) /\
  (!d k i ty. source_abstract1 d k (EFVar i ty) = if i = d then EBVar k else EFVar i ty) /\
  (!d k u. source_abstract1 d k (ESort u) = ESort u) /\
  (!d k c us. source_abstract1 d k (EConst c us) = EConst c us) /\
  (!d k f a. source_abstract1 d k (EApp f a) = EApp (source_abstract1 d k f) (source_abstract1 d k a)) /\
  (!d k A b. source_abstract1 d k (ELam A b) = ELam (source_abstract1 d k A) (source_abstract1 d (SUC k) b)) /\
  (!d k A B. source_abstract1 d k (EForall A B) = EForall (source_abstract1 d k A) (source_abstract1 d (SUC k) B)) /\
  (!d k ty a b. source_abstract1 d k (ELet ty a b) = ELet (source_abstract1 d k ty) (source_abstract1 d k a) (source_abstract1 d (SUC k) b)) /\
  (!d k l. source_abstract1 d k (ELit l) = ELit l) /\
  (!d k tn i sub. source_abstract1 d k (EProj tn i sub) = EProj tn i (source_abstract1 d k sub))`;;
let SOURCE_CLOSEN = new_recursive_definition expr_RECURSION
 `(!d k i. source_closeN d k (EBVar i) = EBVar i) /\
  (!d k i ty. source_closeN d k (EFVar i ty) = EBVar (k+(d-1-i))) /\
  (!d k u. source_closeN d k (ESort u) = ESort u) /\
  (!d k c us. source_closeN d k (EConst c us) = EConst c us) /\
  (!d k f a. source_closeN d k (EApp f a) = EApp (source_closeN d k f) (source_closeN d k a)) /\
  (!d k A b. source_closeN d k (ELam A b) = ELam (source_closeN d k A) (source_closeN d (SUC k) b)) /\
  (!d k A B. source_closeN d k (EForall A B) = EForall (source_closeN d k A) (source_closeN d (SUC k) B)) /\
  (!d k ty a b. source_closeN d k (ELet ty a b) = ELet (source_closeN d k ty) (source_closeN d k a) (source_closeN d (SUC k) b)) /\
  (!d k l. source_closeN d k (ELit l) = ELit l) /\
  (!d k tn i sub. source_closeN d k (EProj tn i sub) = EProj tn i (source_closeN d k sub))`;;
let SOURCE_BVARBOUND = new_recursive_definition expr_RECURSION
 `(!i. source_bvarBound  (EBVar i) = SUC i) /\
  (!i ty. source_bvarBound  (EFVar i ty) = 0) /\
  (!u. source_bvarBound  (ESort u) = 0) /\
  (!c us. source_bvarBound  (EConst c us) = 0) /\
  (!f a. source_bvarBound  (EApp f a) = MAX (source_bvarBound f) (source_bvarBound a)) /\
  (!A b. source_bvarBound  (ELam A b) = MAX (source_bvarBound A) (PRE (source_bvarBound b))) /\
  (!A B. source_bvarBound  (EForall A B) = MAX (source_bvarBound A) (PRE (source_bvarBound B))) /\
  (!ty a b. source_bvarBound  (ELet ty a b) = MAX (MAX (source_bvarBound ty) (source_bvarBound a)) (PRE (source_bvarBound b))) /\
  (!l. source_bvarBound  (ELit l) = 0) /\
  (!tn i sub. source_bvarBound  (EProj tn i sub) = source_bvarBound sub)`;;
let SOURCE_FVARRANGE = new_recursive_definition expr_RECURSION
 `(!i. source_fvarRange  (EBVar i) = 0) /\
  (!i ty. source_fvarRange  (EFVar i ty) = SUC i) /\
  (!u. source_fvarRange  (ESort u) = 0) /\
  (!c us. source_fvarRange  (EConst c us) = 0) /\
  (!f a. source_fvarRange  (EApp f a) = MAX (source_fvarRange f) (source_fvarRange a)) /\
  (!A b. source_fvarRange  (ELam A b) = MAX (source_fvarRange A) (source_fvarRange b)) /\
  (!A B. source_fvarRange  (EForall A B) = MAX (source_fvarRange A) (source_fvarRange B)) /\
  (!ty a b. source_fvarRange  (ELet ty a b) = MAX (MAX (source_fvarRange ty) (source_fvarRange a)) (source_fvarRange b)) /\
  (!l. source_fvarRange  (ELit l) = 0) /\
  (!tn i sub. source_fvarRange  (EProj tn i sub) = source_fvarRange sub)`;;
let SOURCE_FVARLEAVES = new_recursive_definition expr_RECURSION
 `(!i. source_fvarLeaves  (EBVar i) = []) /\
  (!i ty. source_fvarLeaves  (EFVar i ty) = CONS (i,ty) (source_fvarLeaves ty)) /\
  (!u. source_fvarLeaves  (ESort u) = []) /\
  (!c us. source_fvarLeaves  (EConst c us) = []) /\
  (!f a. source_fvarLeaves  (EApp f a) = APPEND (source_fvarLeaves f) (source_fvarLeaves a)) /\
  (!A b. source_fvarLeaves  (ELam A b) = APPEND (source_fvarLeaves A) (source_fvarLeaves b)) /\
  (!A B. source_fvarLeaves  (EForall A B) = APPEND (source_fvarLeaves A) (source_fvarLeaves B)) /\
  (!ty a b. source_fvarLeaves  (ELet ty a b) = APPEND (source_fvarLeaves ty) (APPEND (source_fvarLeaves a) (source_fvarLeaves b))) /\
  (!l. source_fvarLeaves  (ELit l) = []) /\
  (!tn i sub. source_fvarLeaves  (EProj tn i sub) = source_fvarLeaves sub)`;;
let SOURCE_WSCOPED = new_recursive_definition expr_RECURSION
 `(!d i. source_wscoped d (EBVar i) <=> T) /\
  (!d i ty. source_wscoped d (EFVar i ty) <=> i < d /\ source_wscoped i ty) /\
  (!d u. source_wscoped d (ESort u) <=> T) /\
  (!d c us. source_wscoped d (EConst c us) <=> T) /\
  (!d f a. source_wscoped d (EApp f a) <=> source_wscoped d f /\ source_wscoped d a) /\
  (!d A b. source_wscoped d (ELam A b) <=> source_wscoped d A /\ source_wscoped d b) /\
  (!d A B. source_wscoped d (EForall A B) <=> source_wscoped d A /\ source_wscoped d B) /\
  (!d ty a b. source_wscoped d (ELet ty a b) <=> source_wscoped d ty /\ source_wscoped d a /\ source_wscoped d b) /\
  (!d l. source_wscoped d (ELit l) <=> T) /\
  (!d tn i sub. source_wscoped d (EProj tn i sub) <=> source_wscoped d sub)`;;
let SOURCE_NEUTRAL = new_recursive_definition expr_RECURSION
 `(!i. source_neutral  (EBVar i) <=> F) /\
  (!i ty. source_neutral  (EFVar i ty) <=> T) /\
  (!u. source_neutral  (ESort u) <=> T) /\
  (!c us. source_neutral  (EConst c us) <=> T) /\
  (!f a. source_neutral  (EApp f a) <=> source_neutral f) /\
  (!A b. source_neutral  (ELam A b) <=> F) /\
  (!A B. source_neutral  (EForall A B) <=> T) /\
  (!ty a b. source_neutral  (ELet ty a b) <=> F) /\
  (!l. source_neutral  (ELit l) <=> T) /\
  (!tn i sub. source_neutral  (EProj tn i sub) <=> T)`;;
let SOURCE_INSTANTIATELEVELS = new_recursive_definition expr_RECURSION
 `(!ks vs i. source_instantiateLevels ks vs (EBVar i) = EBVar i) /\
  (!ks vs i ty. source_instantiateLevels ks vs (EFVar i ty) = EFVar i (source_instantiateLevels ks vs ty)) /\
  (!ks vs u. source_instantiateLevels ks vs (ESort u) = ESort (uc_subst ks vs u)) /\
  (!ks vs c us. source_instantiateLevels ks vs (EConst c us) = EConst c (MAP (uc_subst ks vs) us)) /\
  (!ks vs f a. source_instantiateLevels ks vs (EApp f a) = EApp (source_instantiateLevels ks vs f) (source_instantiateLevels ks vs a)) /\
  (!ks vs A b. source_instantiateLevels ks vs (ELam A b) = ELam (source_instantiateLevels ks vs A) (source_instantiateLevels ks vs b)) /\
  (!ks vs A B. source_instantiateLevels ks vs (EForall A B) = EForall (source_instantiateLevels ks vs A) (source_instantiateLevels ks vs B)) /\
  (!ks vs ty a b. source_instantiateLevels ks vs (ELet ty a b) = ELet (source_instantiateLevels ks vs ty) (source_instantiateLevels ks vs a) (source_instantiateLevels ks vs b)) /\
  (!ks vs l. source_instantiateLevels ks vs (ELit l) = ELit l) /\
  (!ks vs tn i sub. source_instantiateLevels ks vs (EProj tn i sub) = EProj tn i (source_instantiateLevels ks vs sub))`;;

let SOURCE_READ_AT = new_definition `source_readAt d e = source_closeN d 0 e`;;
let SOURCE_LEAVES_SUB = new_definition `source_leavesSub e' e <=> !l. MEM l (source_fvarLeaves e') ==> MEM l (source_fvarLeaves e)`;;
let SOURCE_LEAVES_BOUNDED = new_definition `source_leavesBounded e <=> !i ty. MEM (i,ty) (source_fvarLeaves e) ==> source_bvarBound ty = 0`;;
let SOURCE_FRAME = new_definition `source_frame d e <=> source_wscoped d e /\ source_bvarBound e = 0 /\ source_leavesBounded e`;;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_LEAVES_SUB_REFL\n%!";;
let SOURCE_LEAVES_SUB_REFL = prove (`!e. source_leavesSub e e`, REWRITE_TAC[SOURCE_LEAVES_SUB]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_LEAVES_SUB_TRANS\n%!";;
let SOURCE_LEAVES_SUB_TRANS = prove
 (`!a b c. source_leavesSub a b /\ source_leavesSub b c ==> source_leavesSub a c`,
  REWRITE_TAC[SOURCE_LEAVES_SUB] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_LEAVES_BOUNDED_SUB\n%!";;
let SOURCE_LEAVES_BOUNDED_SUB = prove
 (`!e e'. source_leavesSub e' e /\ source_leavesBounded e ==> source_leavesBounded e'`,
  REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_LEAVES_BOUNDED] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_WSCOPED_MONO\n%!";;
let SOURCE_WSCOPED_MONO = prove
 (`!e d d'. d <= d' /\ source_wscoped d e ==> source_wscoped d' e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WSCOPED] THEN
  MESON_TAC[LTE_TRANS]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_WSCOPED_RANGE\n%!";;
let SOURCE_WSCOPED_RANGE = prove
 (`!e d. source_wscoped d e ==> source_fvarRange e <= d`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WSCOPED; SOURCE_FVARRANGE; LE_0; UC_MAX_LE; LE_SUC_LT] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_INSTANTIATE_LEAVES\n%!";;
let SOURCE_INSTANTIATE_LEAVES = prove
 (`!e v k l. MEM l (source_fvarLeaves (source_inst1 v k e)) ==> MEM l (source_fvarLeaves e) \/ MEM l (source_fvarLeaves v)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1; SOURCE_FVARLEAVES; MEM_APPEND; MEM] THEN
  REPEAT (GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FVARLEAVES; MEM]) THEN ASM_REWRITE_TAC[SOURCE_FVARLEAVES; MEM] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_INSTANTIATE_WSCOPED\n%!";;
let SOURCE_INSTANTIATE_WSCOPED = prove
 (`!e v k d. source_wscoped d e /\ source_wscoped d v ==> source_wscoped d (source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1; SOURCE_WSCOPED] THEN
  REPEAT (GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_WSCOPED] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_INSTANTIATE_BOUNDED_LEAVES\n%!";;
let SOURCE_INSTANTIATE_BOUNDED_LEAVES = prove
 (`!e v k. source_leavesBounded e /\ source_leavesBounded v ==> source_leavesBounded (source_inst1 v k e)`,
  REWRITE_TAC[SOURCE_LEAVES_BOUNDED] THEN MESON_TAC[SOURCE_INSTANTIATE_LEAVES]);;
let SOURCE_PRE_LE = prove
 (`!n k. PRE n <= k <=> n <= SUC k`,
  INDUCT_TAC THEN REWRITE_TAC[PRE; LE_0; LE_SUC]);;
let SOURCE_OFFSET_SUC = prove
 (`!d i k. i < d ==> k + (SUC d - 1 - i) = SUC k + (d - 1 - i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_EXISTS] THEN DISCH_THEN(CHOOSE_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SUC_SUB1; ADD_SUB2] THEN ONCE_REWRITE_TAC[ADD_SUC] THEN
  REWRITE_TAC[SUC_SUB1; ADD_SUB2; ADD_CLAUSES]);;
let SOURCE_OFFSET_ADD = prove
 (`!d i amount. i < d ==> (d + amount) - 1 - i = (d - 1 - i) + amount`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_EXISTS] THEN DISCH_THEN(CHOOSE_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ADD_CLAUSES; SUC_SUB1; GSYM ADD_ASSOC; ADD_SUB2]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_CLOSE_OPEN_BINDER\n%!";;
let SOURCE_CLOSE_OPEN_BINDER = prove
 (`!e d ty k. source_fvarRange e <= d /\ source_bvarBound e <= SUC k ==>
    source_closeN (SUC d) k (source_inst1 (EFVar d ty) k e) = source_closeN d (SUC k) e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND; UC_MAX_LE; SOURCE_PRE_LE; SOURCE_INST1; SOURCE_CLOSEN; LE_0; LE_SUC] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_CLOSEN; SUC_SUB1; SUB_REFL; ADD_CLAUSES; injectivity "kexpr"] THEN
  ASM_MESON_TAC[REWRITE_RULE[SUC_SUB1; ADD_CLAUSES] SOURCE_OFFSET_SUC; LE_SUC_LT; NOT_LT]);;
let SOURCE_RANGE_INSTANTIATE_BOUND = prove
 (`!e v k bound. source_fvarRange e <= bound /\ source_fvarRange v <= bound ==>
    source_fvarRange (source_inst1 v k e) <= bound`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; UC_MAX_LE; SOURCE_INST1; LE_0] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_FVARRANGE; LE_0; UC_MAX_LE] THEN ASM_MESON_TAC[]);;
let SOURCE_BOUND_INSTANTIATE = prove
 (`!e v k. source_bvarBound v = 0 /\ source_bvarBound e <= SUC k ==>
    source_bvarBound (source_inst1 v k e) <= k`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BVARBOUND; UC_MAX_LE; SOURCE_PRE_LE; SOURCE_INST1; LE_0; LE_SUC] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_BVARBOUND; LE_0; UC_MAX_LE; SOURCE_PRE_LE; LE_SUC_LT] THEN
  ASM_MESON_TAC[LE_LT; NOT_LT]);;
let SOURCE_FRAME_INSTANTIATE = prove
 (`!d body v. source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body /\ source_frame d v ==>
    source_frame d (source_inst1 v 0 body)`,
  REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_INSTANTIATE_WSCOPED; SOURCE_BOUND_INSTANTIATE; SOURCE_INSTANTIATE_BOUNDED_LEAVES; ONE; LE]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_CLOSE_ADD\n%!";;
let SOURCE_CLOSE_ADD = prove
 (`!e d amount k. source_fvarRange e <= d /\ source_bvarBound e <= k ==>
    source_closeN (d+amount) k e = liftN amount k (source_closeN d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND; UC_MAX_LE; SOURCE_PRE_LE; SOURCE_CLOSEN; liftN; LE_0] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LE_SUC_LT]) THEN
  ASM_SIMP_TAC[injectivity "kexpr"; SOURCE_OFFSET_ADD; ADD_ASSOC] THEN
  ASM_MESON_TAC[NOT_LT; LE_ADD; LE_SUC_LT]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_CLOSE_SHIFT_CURSOR\n%!";;
let SOURCE_CLOSE_SHIFT_CURSOR = prove
 (`!e d amount k. source_bvarBound e <= k ==>
    source_closeN d (k+amount) e = liftN amount k (source_closeN d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BVARBOUND; UC_MAX_LE; SOURCE_PRE_LE; SOURCE_CLOSEN; liftN; LE_0] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LE_SUC_LT]) THEN
  ASM_REWRITE_TAC[injectivity "kexpr"; ADD_CLAUSES] THEN
  TRY(fun g -> ACCEPT_TAC(AC ADD_AC (snd g)) g) THEN
  ASM_MESON_TAC[NOT_LT; LE_ADD; LE_SUC_LT; ADD_CLAUSES]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_CLOSE_ABSTRACT\n%!";;
let SOURCE_CLOSE_ABSTRACT = prove
 (`!e d k. source_fvarRange e <= SUC d ==>
    source_closeN d (SUC k) (source_abstract1 d k e) = source_closeN (SUC d) k e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; UC_MAX_LE; SOURCE_ABSTRACT1; SOURCE_CLOSEN; LE_0; LE_SUC] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_CLOSEN; SUC_SUB1; SUB_REFL; ADD_CLAUSES; injectivity "kexpr"] THEN
  ASM_MESON_TAC[REWRITE_RULE[SUC_SUB1; ADD_CLAUSES] SOURCE_OFFSET_SUC; LE_LT]);;
let SOURCE_CLOSED_LIFT = prove
 (`!e d k. source_bvarBound e = 0 ==> source_closeN d k e = liftN k 0 (source_closeN d 0 e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`e:kexpr`; `d:num`; `k:num`; `0`] SOURCE_CLOSE_SHIFT_CURSOR) THEN
  ASM_REWRITE_TAC[LE_0; ADD_CLAUSES]);;
let SOURCE_SUCC_OFFSET_LT = prove
 (`!k n. k < SUC k + n`, REWRITE_TAC[GSYM LE_SUC_LT; LE_ADD]);;
let () = Printf.printf "[SOURCE SYNTAX] SOURCE_CLOSE_INSTANTIATE\n%!";;
let SOURCE_CLOSE_INSTANTIATE = prove
 (`!e v d k. source_fvarRange e <= d /\ source_bvarBound e <= SUC k /\ source_bvarBound v = 0 ==>
    source_closeN d k (source_inst1 v k e) = inst (source_closeN d (SUC k) e) (source_closeN d 0 v) k`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND; UC_MAX_LE; SOURCE_PRE_LE; SOURCE_INST1; SOURCE_CLOSEN; inst; LE_0; LE_SUC] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_CLOSEN; inst; SUC_SUB1; SUB_REFL; ADD_CLAUSES; injectivity "kexpr"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN TRY(FIRST_ASSUM CONTR_TAC) THEN
  TRY(MATCH_MP_TAC SOURCE_CLOSED_LIFT THEN ASM_REWRITE_TAC[] THEN FAIL_TAC "not closed lifting") THEN
  ASM_MESON_TAC[REWRITE_RULE[ADD_CLAUSES] SOURCE_SUCC_OFFSET_LT; LT_TRANS; LT_REFL; NOT_LT; LE_LT]);;
let SOURCE_LEAF_SCOPED = prove
 (`!e d i ty. source_wscoped d e /\ MEM (i,ty) (source_fvarLeaves e) ==> i < d /\ source_wscoped i ty`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_WSCOPED; SOURCE_FVARLEAVES; MEM; MEM_APPEND; PAIR_EQ] THEN MESON_TAC[LT_TRANS]);;
let SOURCE_FRAME_FVAR_TYPE = prove
 (`!d i ty. source_frame d (EFVar i ty) ==> source_frame d ty /\ source_leavesSub ty (EFVar i ty)`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; SOURCE_LEAVES_BOUNDED; SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM; PAIR_EQ] THEN
  MESON_TAC[SOURCE_WSCOPED_MONO; LE_LT]);;
let SOURCE_CLOSE_NO_FVARS = prove
 (`!e d k. source_fvarRange e = 0 ==> source_closeN d k e = e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; LEVEL_MAX_ZERO; NOT_SUC; SOURCE_CLOSEN] THEN MESON_TAC[]);;

let source_syntax_theorems = [
  "SOURCE_LEAVES_SUB_REFL",SOURCE_LEAVES_SUB_REFL;
  "SOURCE_LEAVES_SUB_TRANS",SOURCE_LEAVES_SUB_TRANS;
  "SOURCE_LEAVES_BOUNDED_SUB",SOURCE_LEAVES_BOUNDED_SUB;
  "SOURCE_WSCOPED_MONO",SOURCE_WSCOPED_MONO;
  "SOURCE_WSCOPED_RANGE",SOURCE_WSCOPED_RANGE;
  "SOURCE_INSTANTIATE_LEAVES",SOURCE_INSTANTIATE_LEAVES;
  "SOURCE_INSTANTIATE_WSCOPED",SOURCE_INSTANTIATE_WSCOPED;
  "SOURCE_INSTANTIATE_BOUNDED_LEAVES",SOURCE_INSTANTIATE_BOUNDED_LEAVES;
  "SOURCE_PRE_LE",SOURCE_PRE_LE;
  "SOURCE_OFFSET_SUC",SOURCE_OFFSET_SUC;
  "SOURCE_OFFSET_ADD",SOURCE_OFFSET_ADD;
  "SOURCE_CLOSE_OPEN_BINDER",SOURCE_CLOSE_OPEN_BINDER;
  "SOURCE_RANGE_INSTANTIATE_BOUND",SOURCE_RANGE_INSTANTIATE_BOUND;
  "SOURCE_BOUND_INSTANTIATE",SOURCE_BOUND_INSTANTIATE;
  "SOURCE_FRAME_INSTANTIATE",SOURCE_FRAME_INSTANTIATE;
  "SOURCE_CLOSE_ADD",SOURCE_CLOSE_ADD;
  "SOURCE_CLOSE_SHIFT_CURSOR",SOURCE_CLOSE_SHIFT_CURSOR;
  "SOURCE_CLOSE_ABSTRACT",SOURCE_CLOSE_ABSTRACT;
  "SOURCE_CLOSED_LIFT",SOURCE_CLOSED_LIFT;
  "SOURCE_SUCC_OFFSET_LT",SOURCE_SUCC_OFFSET_LT;
  "SOURCE_CLOSE_INSTANTIATE",SOURCE_CLOSE_INSTANTIATE;
  "SOURCE_LEAF_SCOPED",SOURCE_LEAF_SCOPED;
  "SOURCE_FRAME_FVAR_TYPE",SOURCE_FRAME_FVAR_TYPE;
  "SOURCE_CLOSE_NO_FVARS",SOURCE_CLOSE_NO_FVARS;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE SYNTAX VERIFIED] %s\n%!" name) source_syntax_theorems;;
