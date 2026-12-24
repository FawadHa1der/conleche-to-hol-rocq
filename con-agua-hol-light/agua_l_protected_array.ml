(* ========================================================================= *)
(* agua_l_protected_array.ml: Faithful HOL Light port of                     *)
(* `AguaLProtectedArray.v`:                                                  *)
(*   A static source-level footprint check (`l_array_safeb` /                *)
(*   `l_array_program_safeb`) over all 17 `L` statements (`LS_Skip`,         *)
(*   `LS_Assign`, `LS_St8`, `LS_St64`, `LS_Seq`, `LS_Ite`, `LS_While`,       *)
(*   `LS_Break`, `LS_Return`, `LS_Call`, `LS_Stop`, `LS_GSet`, `LS_St64T`,   *)
(*   `LS_Copy64`, `LS_Copy8W`, `LS_Scan8`, `LS_St32T`) guarantees that an    *)
(*   entire tiered word-array family (`tier_arr a = protected`) is preserved *)
(*   across arbitrary recursive calls, loops, packed stores, and bulk copies *)
(*   (`L_STEP_ARRAY_PRESERVED`, `L_EXEC_ARRAY_PRESERVED`,                    *)
(*   `L_CALL_ARRAY_PRESERVED`, `L_RUN_ARRAY_PRESERVED`).                     *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open Agua_l_syntax;;

(* ------------------------------------------------------------------------- *)
(* Static array footprint checker                                            *)
(* ------------------------------------------------------------------------- *)
let l_warr_array = new_recursive_definition l_warr_RECURSION
 `(!n. l_warr_array (LW_Plain n) = n) /\
  (!n t. l_warr_array (LW_Tier n t) = n)`;;

let l_array_safeb = new_recursive_definition l_stmt_RECURSION
 `(!prot calls. l_array_safeb prot calls LS_Skip <=> T) /\
  (!prot calls x e. l_array_safeb prot calls (LS_Assign x e) <=> T) /\
  (!prot calls a i e. l_array_safeb prot calls (LS_St8 a i e) <=> T) /\
  (!prot calls a i e. l_array_safeb prot calls (LS_St64 a i e) <=> ~(a = prot)) /\
  (!prot calls a b. l_array_safeb prot calls (LS_Seq a b) <=>
     l_array_safeb prot calls a /\ l_array_safeb prot calls b) /\
  (!prot calls c a b. l_array_safeb prot calls (LS_Ite c a b) <=>
     l_array_safeb prot calls a /\ l_array_safeb prot calls b) /\
  (!prot calls c a. l_array_safeb prot calls (LS_While c a) <=>
     l_array_safeb prot calls a) /\
  (!prot calls. l_array_safeb prot calls LS_Break <=> T) /\
  (!prot calls es. l_array_safeb prot calls (LS_Return es) <=> T) /\
  (!prot calls xs f args. l_array_safeb prot calls (LS_Call xs f args) <=> calls f) /\
  (!prot calls e. l_array_safeb prot calls (LS_Stop e) <=> T) /\
  (!prot calls g e. l_array_safeb prot calls (LS_GSet g e) <=> T) /\
  (!prot calls a t i e. l_array_safeb prot calls (LS_St64T a t i e) <=> ~(a = prot)) /\
  (!prot calls d di a si n. l_array_safeb prot calls (LS_Copy64 d di a si n) <=>
     ~(l_warr_array d = prot)) /\
  (!prot calls d di a si n. l_array_safeb prot calls (LS_Copy8W d di a si n) <=>
     ~(l_warr_array d = prot)) /\
  (!prot calls x a i e cl. l_array_safeb prot calls (LS_Scan8 x a i e cl) <=> T) /\
  (!prot calls a t i e. l_array_safeb prot calls (LS_St32T a t i e) <=> ~(a = prot))`;;

let l_array_closed = new_definition
 `l_array_closed prot calls (p:((num list)#l_fundecl) list) <=>
    !name fd. calls name /\ l_lookup p name = SOME fd ==>
              l_array_safeb prot calls (fd_body fd)`;;

let l_array_program_safeb = new_definition
 `l_array_program_safeb prot calls (p:((num list)#l_fundecl) list) <=>
    ALL (\entry. ~(calls (FST entry)) \/ l_array_safeb prot calls (fd_body (SND entry))) p`;;

let L_ARRAY_PROGRAM_CLOSED = prove
 (`!prot calls p.
     l_array_program_safeb prot calls p ==>
     l_array_closed prot calls p`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[l_array_program_safeb; l_array_closed; ALL; l_lookup] THENL
   [REPEAT STRIP_TAC THEN
    POP_ASSUM (MP_TAC o REWRITE_RULE[distinctness "option"]) THEN
    REWRITE_TAC[];
    BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    X_GEN_TAC `name:num list` THEN X_GEN_TAC `fd:l_fundecl` THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[injectivity "option"] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      POP_ASSUM (fun hc -> POP_ASSUM (fun heq ->
        POP_ASSUM (fun _ -> POP_ASSUM (fun hhead ->
          ACCEPT_TAC (REWRITE_RULE[heq; hc] hhead)))));
      DISCH_TAC THEN
      POP_ASSUM (fun hreq -> POP_ASSUM (fun _ -> POP_ASSUM (fun hall ->
        POP_ASSUM (fun _ -> POP_ASSUM (fun ih ->
          MP_TAC (REWRITE_RULE[l_array_program_safeb; l_array_closed; hall] ih) THEN
          DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `name:num list` THEN ACCEPT_TAC hreq)))))]]);;

(* ------------------------------------------------------------------------- *)
(* Semantic preservation predicates and heap-update frame lemmas             *)
(* ------------------------------------------------------------------------- *)
let l_array_preserved = new_definition
 `l_array_preserved prot s t <=>
    !a. tier_arr a = prot ==> l_words (l_heap t) a = l_words (l_heap s) a`;;

let l_array_sound = new_definition
 `l_array_sound prot calls (k:l_stmt->l_state->(l_signal#l_state) l_result) <=>
    !c s r t. l_array_safeb prot calls c /\ k c s = LOk (r, t) ==>
              l_array_preserved prot s t`;;

let L_ARRAY_PRESERVED_REFL = prove
 (`!prot s. l_array_preserved prot s s`,
  REWRITE_TAC[l_array_preserved]);;

let L_ARRAY_PRESERVED_TRANS = prove
 (`!prot s t u.
     l_array_preserved prot s t /\ l_array_preserved prot t u ==>
     l_array_preserved prot s u`,
  REWRITE_TAC[l_array_preserved] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `l_words (l_heap t) a` THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let L_BIND_OK_EQ = prove
 (`!(r:A l_result) (f:A->B l_result) (y:B).
     l_bind r f = LOk y <=> ?x. r = LOk x /\ f x = LOk y`,
  GEN_TAC THEN MP_TAC (ISPEC `r:A l_result` (cases "l_result")) THEN
  DISCH_THEN (DISJ_CASES_THEN2
    (X_CHOOSE_THEN `x:A` SUBST1_TAC)
    (X_CHOOSE_THEN `e:l_error` SUBST1_TAC)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[l_bind; distinctness "l_result"; injectivity "l_result"] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN (X_CHOOSE_THEN `x':A` (CONJUNCTS_THEN2 SUBST1_TAC ACCEPT_TAC))]);;

let L_SET_LOCS_HEAP = prove
 (`!xs s vs. l_heap (l_set_locs xs s vs) = l_heap s`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[l_set_locs] THEN
  ASM_REWRITE_TAC[l_set_loc; l_heap]);;

let L_EVAL_WARR_ARRAY = prove
 (`!w s d. l_eval_warr w s = LOk d ==> tier_arr d = l_warr_array w`,
  MATCH_MP_TAC l_warr_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[l_eval_warr; l_warr_array; injectivity "l_result"] THENL
   [DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[l_tier0; tier_arr];
    REWRITE_TAC[L_BIND_OK_EQ; injectivity "l_result"] THEN
    DISCH_THEN (X_CHOOSE_THEN `u:word64` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[l_tierA; tier_arr]]);;

let L_SET64_WORDS_OTHER = prove
 (`!m d i v a. ~(tier_arr d = tier_arr a) ==> l_words (l_set64 m d i v) a = l_words m a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[l_set64; l_words] THEN
  COND_CASES_TAC THENL
   [POP_ASSUM SUBST_ALL_TAC THEN
    POP_ASSUM (MP_TAC o REWRITE_RULE[]) THEN REWRITE_TAC[];
    REFL_TAC]);;

let L_SET32_WORDS_OTHER = prove
 (`!m d i v a. ~(tier_arr d = tier_arr a) ==> l_words (l_set32 m d i v) a = l_words m a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[l_set32; LET_DEF; LET_END_DEF] THEN
  BETA_TAC THEN MATCH_MP_TAC L_SET64_WORDS_OTHER THEN FIRST_ASSUM ACCEPT_TAC);;

let L_COPY64_WORDS_OTHER = prove
 (`!n m d di s si a. ~(tier_arr d = tier_arr a) ==>
     l_words (l_copy64 n m d di s si) a = l_words m a`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[l_copy64] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL
    [`l_set64 m d di (l_get_d (W64 0) (l_words m s) (U64 si))`;
     `d:l_tiered`; `w64_add di (W64 1)`; `s:l_tiered`; `w64_add si (W64 1)`; `a:l_tiered`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC L_SET64_WORDS_OTHER THEN FIRST_ASSUM ACCEPT_TAC);;

let L_COPY8W_WORDS_OTHER = prove
 (`!n m d di bs si a. ~(tier_arr d = tier_arr a) ==>
     l_words (l_copy8w n m d di bs si) a = l_words m a`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[l_copy8w] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL
    [`l_set64 m d di (W64 (U8 (l_get_d (B8 0) bs (U64 si))))`;
     `d:l_tiered`; `w64_add di (W64 1)`; `bs:byte8 list`; `w64_add si (W64 1)`; `a:l_tiered`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC L_SET64_WORDS_OTHER THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Call, step, exec, and run preservation theorems                           *)
(* ------------------------------------------------------------------------- *)
let L_INVOKE_ARRAY_PRESERVED = prove
 (`!prot calls p k name args s vs t.
     l_array_closed prot calls p /\
     l_array_sound prot calls k /\
     calls name /\
     l_invoke p k name args s = LOk (vs, t) ==>
     l_array_preserved prot s t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_invoke] THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `fd:l_fundecl` (fun h -> SUBST1_TAC h THEN ASSUME_TAC h))
    (ISPEC `l_lookup (p:((num list)#l_fundecl) list) (name:num list)` (cases "option")) THEN
  REWRITE_TAC[distinctness "l_result"] THEN
  REWRITE_TAC[L_BIND_OK_EQ; injectivity "l_result"; PAIR_EQ] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `res:l_signal#l_state`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))))))) THEN
  MP_TAC (ISPEC `res:l_signal#l_state` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `sig:l_signal` (X_CHOOSE_THEN `u:l_state` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[l_array_preserved; l_heap] THEN
  X_GEN_TAC `a:l_tiered` THEN DISCH_TAC THEN
  SUBGOAL_THEN `l_array_preserved prot (MK_l_state (l_heap s) (l_locals_init args)) u` MP_TAC THENL
   [MP_TAC (ASSUME `l_array_sound prot calls (k:l_stmt->l_state->(l_signal#l_state) l_result)`) THEN
    REWRITE_TAC[l_array_sound] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`fd_body fd`; `sig:l_signal`] THEN
    CONJ_TAC THENL
     [MP_TAC (ASSUME `l_array_closed prot calls (p:((num list)#l_fundecl) list)`) THEN
      REWRITE_TAC[l_array_closed] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXISTS_TAC `name:num list` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[l_array_preserved; l_heap] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let L_STEP_ARRAY_PRESERVED = prove
 (`!prot calls p k.
     l_array_closed prot calls p /\ l_array_sound prot calls k ==>
     l_array_sound prot calls (l_step p k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[l_array_sound] THEN
  MATCH_MP_TAC l_stmt_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[l_array_safeb; l_step] THENL
   [(* 1. LS_Skip *)
    REWRITE_TAC[injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_ACCEPT_TAC L_ARRAY_PRESERVED_REFL;
    (* 2. LS_Assign *)
    REWRITE_TAC[L_BIND_OK_EQ; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (X_CHOOSE_THEN `v:word64`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    REWRITE_TAC[l_array_preserved; l_set_loc; l_heap];
    (* 3. LS_St8 *)
    REWRITE_TAC[L_BIND_OK_EQ] THEN
    DISCH_THEN (X_CHOOSE_THEN `j:word64`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `v:word64` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "l_result"; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[l_array_preserved; l_set_heap; l_set8; l_heap; l_words];
    (* 4. LS_St64 *)
    REWRITE_TAC[L_BIND_OK_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `j:word64`
        (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `v:word64` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "l_result"; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[l_array_preserved; l_set_heap; l_heap] THEN
    X_GEN_TAC `b:l_tiered` THEN DISCH_TAC THEN
    MATCH_MP_TAC L_SET64_WORDS_OTHER THEN
    ASM_REWRITE_TAC[l_tier0; tier_arr];
    (* 5. LS_Seq *)
    DISCH_THEN (fun hih ->
      let iha = CONJUNCT1 hih and ihb = CONJUNCT2 hih in
      REPEAT GEN_TAC THEN REWRITE_TAC[l_array_safeb; l_step; L_BIND_OK_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
        (X_CHOOSE_THEN `res:l_signal#l_state` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
      MP_TAC (ISPEC `res:l_signal#l_state` PAIR_SURJECTIVE) THEN
      DISCH_THEN (X_CHOOSE_THEN `sig:l_signal` (X_CHOOSE_THEN `mid:l_state` SUBST_ALL_TAC)) THEN
      SUBGOAL_THEN `l_array_preserved prot s mid` ASSUME_TAC THENL
       [MATCH_MP_TAC iha THEN
        EXISTS_TAC `sig:l_signal` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC (ISPEC `sig:l_signal` (cases "l_signal")) THEN
      DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC
        (DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `vs:word64 list` SUBST1_TAC))) THEN
      REWRITE_TAC[injectivity "l_result"; PAIR_EQ] THENL
       [DISCH_TAC THEN
        MATCH_MP_TAC L_ARRAY_PRESERVED_TRANS THEN EXISTS_TAC `mid:l_state` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC ihb THEN
          EXISTS_TAC `r:l_signal` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
        FIRST_ASSUM ACCEPT_TAC]);
    (* 6. LS_Ite *)
    DISCH_THEN (fun hih ->
      let iha = CONJUNCT1 hih and ihb = CONJUNCT2 hih in
      REPEAT GEN_TAC THEN REWRITE_TAC[l_array_safeb; l_step; L_BIND_OK_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
        (X_CHOOSE_THEN `b:bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
      COND_CASES_TAC THEN DISCH_TAC THENL
       [MATCH_MP_TAC iha THEN EXISTS_TAC `r:l_signal` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC ihb THEN EXISTS_TAC `r:l_signal` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);
    (* 7. LS_While *)
    DISCH_THEN (fun ih ->
      REPEAT GEN_TAC THEN REWRITE_TAC[l_array_safeb; l_step; L_BIND_OK_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `b:bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
      COND_CASES_TAC THENL
       [REWRITE_TAC[L_BIND_OK_EQ] THEN
        DISCH_THEN (X_CHOOSE_THEN `res:l_signal#l_state` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
        MP_TAC (ISPEC `res:l_signal#l_state` PAIR_SURJECTIVE) THEN
        DISCH_THEN (X_CHOOSE_THEN `sig:l_signal` (X_CHOOSE_THEN `mid:l_state` SUBST_ALL_TAC)) THEN
        SUBGOAL_THEN `l_array_preserved prot s mid` ASSUME_TAC THENL
         [MATCH_MP_TAC ih THEN
          EXISTS_TAC `sig:l_signal` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        MP_TAC (ISPEC `sig:l_signal` (cases "l_signal")) THEN
        DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC
          (DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `vs:word64 list` SUBST1_TAC))) THEN
        REWRITE_TAC[injectivity "l_result"; PAIR_EQ] THENL
         [DISCH_TAC THEN
          MATCH_MP_TAC L_ARRAY_PRESERVED_TRANS THEN EXISTS_TAC `mid:l_state` THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            UNDISCH_TAC `l_array_sound prot calls (k:l_stmt->l_state->(l_signal#l_state) l_result)` THEN
            REWRITE_TAC[l_array_sound] THEN DISCH_THEN MATCH_MP_TAC THEN
            MAP_EVERY EXISTS_TAC [`LS_While a0 a1`; `r:l_signal`] THEN
            REWRITE_TAC[l_array_safeb] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
          FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[injectivity "l_result"; PAIR_EQ] THEN
        DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
        MATCH_ACCEPT_TAC L_ARRAY_PRESERVED_REFL]);
    (* 8. LS_Break *)
    REWRITE_TAC[injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_ACCEPT_TAC L_ARRAY_PRESERVED_REFL;
    (* 9. LS_Return *)
    REWRITE_TAC[L_BIND_OK_EQ; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (X_CHOOSE_THEN `vs:word64 list`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    MATCH_ACCEPT_TAC L_ARRAY_PRESERVED_REFL;
    (* 10. LS_Call *)
    REWRITE_TAC[L_BIND_OK_EQ; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `vs:word64 list`
        (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `res:(word64 list)#l_state`
            (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))))))) THEN
    MP_TAC (ISPEC `res:(word64 list)#l_state` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `rs:word64 list` (X_CHOOSE_THEN `mid:l_state` SUBST_ALL_TAC)) THEN
    REWRITE_TAC[l_array_preserved; L_SET_LOCS_HEAP] THEN
    SUBGOAL_THEN `l_array_preserved prot s mid` MP_TAC THENL
     [MATCH_MP_TAC L_INVOKE_ARRAY_PRESERVED THEN
      MAP_EVERY EXISTS_TAC
        [`calls:(num list)->bool`; `p:((num list)#l_fundecl) list`;
         `k:l_stmt->l_state->(l_signal#l_state) l_result`;
         `a1:num list`; `vs:word64 list`; `rs:word64 list`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[l_array_preserved]];
    (* 11. LS_Stop *)
    REWRITE_TAC[L_BIND_OK_EQ; distinctness "l_result"] THEN
    DISCH_THEN (X_CHOOSE_THEN `v:word64` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[];
    (* 12. LS_GSet *)
    REWRITE_TAC[L_BIND_OK_EQ; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (X_CHOOSE_THEN `v:word64`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    REWRITE_TAC[l_array_preserved; l_set_heap; l_set_global; l_heap; l_words];
    (* 13. LS_St64T *)
    REWRITE_TAC[L_BIND_OK_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `u:word64` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `j:word64` (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `v:word64` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "l_result"; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[l_array_preserved; l_set_heap; l_heap] THEN
    X_GEN_TAC `b:l_tiered` THEN DISCH_TAC THEN
    MATCH_MP_TAC L_SET64_WORDS_OTHER THEN
    ASM_REWRITE_TAC[l_tierA; tier_arr];
    (* 14. LS_Copy64 *)
    REWRITE_TAC[L_BIND_OK_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `da:l_tiered` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `i:word64` (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `sa:l_tiered` (CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `j:word64` (CONJUNCTS_THEN2 ASSUME_TAC
              (X_CHOOSE_THEN `v:word64` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))))))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "l_result"; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[l_array_preserved; l_set_heap; l_heap] THEN
    X_GEN_TAC `b:l_tiered` THEN DISCH_TAC THEN
    MATCH_MP_TAC L_COPY64_WORDS_OTHER THEN
    SUBGOAL_THEN `tier_arr da = l_warr_array a0` SUBST1_TAC THENL
     [MATCH_MP_TAC L_EVAL_WARR_ARRAY THEN EXISTS_TAC `s:l_state` THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    (* 15. LS_Copy8W *)
    REWRITE_TAC[L_BIND_OK_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `da:l_tiered` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `i:word64` (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `j:word64` (CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `v:word64` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "l_result"; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[l_array_preserved; l_set_heap; l_heap] THEN
    X_GEN_TAC `b:l_tiered` THEN DISCH_TAC THEN
    MATCH_MP_TAC L_COPY8W_WORDS_OTHER THEN
    SUBGOAL_THEN `tier_arr da = l_warr_array a0` SUBST1_TAC THENL
     [MATCH_MP_TAC L_EVAL_WARR_ARRAY THEN EXISTS_TAC `s:l_state` THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    (* 16. LS_Scan8 *)
    REWRITE_TAC[L_BIND_OK_EQ] THEN
    DISCH_THEN (X_CHOOSE_THEN `vi:word64` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `ve:word64` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "l_result"; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[l_array_preserved; l_set_loc; l_heap];
    (* 17. LS_St32T *)
    REWRITE_TAC[L_BIND_OK_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `u:word64` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `j:word64` (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `v:word64` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "l_result"; injectivity "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[l_array_preserved; l_set_heap; l_heap] THEN
    X_GEN_TAC `b:l_tiered` THEN DISCH_TAC THEN
    MATCH_MP_TAC L_SET32_WORDS_OTHER THEN
    ASM_REWRITE_TAC[l_tierA; tier_arr]]);;

let L_EXEC_ARRAY_PRESERVED = prove
 (`!prot calls p fuel.
     l_array_closed prot calls p ==>
     l_array_sound prot calls (l_exec p fuel)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[l_array_sound; l_exec; distinctness "l_result"];
    SUBGOAL_THEN `l_exec p (SUC fuel) = l_step p (l_exec p fuel)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; l_exec]; ALL_TAC] THEN
    MATCH_MP_TAC L_STEP_ARRAY_PRESERVED THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let L_CALL_ARRAY_PRESERVED = prove
 (`!prot calls p fuel name args s vs t.
     l_array_closed prot calls p /\
     calls name /\
     l_invoke p (l_exec p fuel) name args s = LOk (vs, t) ==>
     l_array_preserved prot s t`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC L_INVOKE_ARRAY_PRESERVED THEN
  MAP_EVERY EXISTS_TAC
    [`calls:(num list)->bool`; `p:((num list)#l_fundecl) list`;
     `l_exec p fuel`; `name:num list`; `args:word64 list`; `vs:word64 list`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC L_EXEC_ARRAY_PRESERVED THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let L_RUN_ARRAY_PRESERVED = prove
 (`!prot calls p fuel name args m vs t a.
     l_array_program_safeb prot calls p /\
     calls name /\
     l_run p fuel name args m = LOk (vs, t) /\
     tier_arr a = prot ==>
     l_words t a = l_words m a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_run; L_BIND_OK_EQ; injectivity "l_result"; PAIR_EQ] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `res:(word64 list)#l_state`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))))
        ASSUME_TAC))) THEN
  MP_TAC (ISPEC `res:(word64 list)#l_state` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `rs:word64 list` (X_CHOOSE_THEN `u:l_state` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `l_array_preserved prot (MK_l_state m (l_locals_init [])) u` MP_TAC THENL
   [MATCH_MP_TAC L_CALL_ARRAY_PRESERVED THEN
    MAP_EVERY EXISTS_TAC
      [`calls:(num list)->bool`; `p:((num list)#l_fundecl) list`;
       `fuel:num`; `name:num list`; `args:word64 list`; `rs:word64 list`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC L_ARRAY_PROGRAM_CLOSED THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[l_array_preserved; l_heap] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let L_RUN_ARRAY_LD64_PRESERVED = prove
 (`!prot calls p fuel name args m vs t a i.
     l_array_program_safeb prot calls p /\
     calls name /\
     l_run p fuel name args m = LOk (vs, t) /\
     tier_arr a = prot ==>
     l_ld64 t a i = l_ld64 m a i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[l_ld64] THEN
  SUBGOAL_THEN `l_words t a = l_words m a` SUBST1_TAC THENL
   [MATCH_MP_TAC L_RUN_ARRAY_PRESERVED THEN
    MAP_EVERY EXISTS_TAC
      [`prot:num`; `calls:(num list)->bool`; `p:((num list)#l_fundecl) list`;
       `fuel:num`; `name:num list`; `args:word64 list`; `vs:word64 list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REFL_TAC]);;

let L_RUN_ARRAY_LEN64_PRESERVED = prove
 (`!prot calls p fuel name args m vs t a.
     l_array_program_safeb prot calls p /\
     calls name /\
     l_run p fuel name args m = LOk (vs, t) /\
     tier_arr a = prot ==>
     l_len64 t a = l_len64 m a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[l_len64] THEN
  SUBGOAL_THEN `l_words t a = l_words m a` SUBST1_TAC THENL
   [MATCH_MP_TAC L_RUN_ARRAY_PRESERVED THEN
    MAP_EVERY EXISTS_TAC
      [`prot:num`; `calls:(num list)->bool`; `p:((num list)#l_fundecl) list`;
       `fuel:num`; `name:num list`; `args:word64 list`; `vs:word64 list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let agua_l_protected_array_theorems =
 [ "L_ARRAY_PROGRAM_CLOSED", L_ARRAY_PROGRAM_CLOSED;
   "L_ARRAY_PRESERVED_REFL", L_ARRAY_PRESERVED_REFL;
   "L_ARRAY_PRESERVED_TRANS", L_ARRAY_PRESERVED_TRANS;
   "L_BIND_OK_EQ", L_BIND_OK_EQ;
   "L_SET_LOCS_HEAP", L_SET_LOCS_HEAP;
   "L_EVAL_WARR_ARRAY", L_EVAL_WARR_ARRAY;
   "L_SET64_WORDS_OTHER", L_SET64_WORDS_OTHER;
   "L_SET32_WORDS_OTHER", L_SET32_WORDS_OTHER;
   "L_COPY64_WORDS_OTHER", L_COPY64_WORDS_OTHER;
   "L_COPY8W_WORDS_OTHER", L_COPY8W_WORDS_OTHER;
   "L_INVOKE_ARRAY_PRESERVED", L_INVOKE_ARRAY_PRESERVED;
   "L_STEP_ARRAY_PRESERVED", L_STEP_ARRAY_PRESERVED;
   "L_EXEC_ARRAY_PRESERVED", L_EXEC_ARRAY_PRESERVED;
   "L_CALL_ARRAY_PRESERVED", L_CALL_ARRAY_PRESERVED;
   "L_RUN_ARRAY_PRESERVED", L_RUN_ARRAY_PRESERVED;
   "L_RUN_ARRAY_LD64_PRESERVED", L_RUN_ARRAY_LD64_PRESERVED;
   "L_RUN_ARRAY_LEN64_PRESERVED", L_RUN_ARRAY_LEN64_PRESERVED ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed AguaL protected array theorem: " ^ name);
      Printf.printf "[AGUA L PROTECTED ARRAY VERIFIED] %s\n%!" name)
    agua_l_protected_array_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_l_protected_array";;
