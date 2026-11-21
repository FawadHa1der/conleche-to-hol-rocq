(* SetModel/NestRec: a parameter instance's actual LFP clause and its
   constructor-spine induction. No recursion induction law is assumed. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
let c_sClause = new_definition
 `c_sClause (C:A set_core) w k is op fit (inj:num->num->A list->A) <=>
   c_monoTuple C w k is op /\ c_mapsTuple C w k is op /\
   (?L. c_isClosedTuple C w k is op L) /\
   (!X. c_inTupleSpace C w k is X ==> !m idx x. m<k /\ c_mem C idx(is m) ==>
     (c_mem C x(c_app C(op X m)idx) <=> ?j xs. fit X m idx j xs /\ x=inj m j xs))`;;
let C_SCLAUSE_INJ_MEM = prove
 (`!C w k is op fit inj m idx j xs.
   SetTheoryCore(C:A set_core) /\ c_sClause C w k is op fit inj /\
   m<k /\ c_mem C idx(is m) /\ fit(c_lfpTuple C w k is op)m idx j xs ==>
   c_mem C(inj m j xs)(c_app C(c_lfpTuple C w k is op m)idx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_sClause] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem (C:A set_core)((inj:num->num->A list->A)m j xs)(c_app C(op(c_lfpTuple C w k is op)m)idx)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `c_lfpTuple (C:A set_core) w k is op`) THEN
    ASM_SIMP_TAC[C_LFPTUPLE_MEM] THEN DISCH_THEN(MP_TAC o SPECL[`m:num`;`idx:A`;`(inj:num->num->A list->A)m j xs`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC[`j:num`;`xs:A list`] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL[`C:A set_core`;`w:num`;`k:num`;`is:num->A`;`op:(num->A)->num->A`]C_LFPTUPLE_CLOSED) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];
     REWRITE_TAC[c_tupleLe;c_famLe;c_subset] THEN ASM_MESON_TAC[]]]);;
let C_SCLAUSE_INDUCTION = prove
 (`!C w k is op fit inj P.
   SetTheoryCore(C:A set_core) /\ c_sClause C w k is op fit inj /\
   (!m idx j xs. m<k /\ c_mem C idx(is m) /\
     fit(c_sepTuple C w k is op P)m idx j xs ==> P m idx(inj m j xs)) ==>
   !m idx x. m<k /\ c_mem C idx(is m) /\ c_mem C x(c_app C(c_lfpTuple C w k is op m)idx) ==> P m idx x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_sClause] THEN STRIP_TAC THEN
  MATCH_MP_TAC C_LFPTUPLE_INDUCTION THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`idx:A`;`x:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j xs. (fit:(num->A)->num->A->num->A list->bool)(c_sepTuple C w k is op P)m idx j xs /\ x=(inj:num->num->A list->A)m j xs`
   (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `xs:A list` STRIP_ASSUME_TAC)) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `c_sepTuple (C:A set_core) w k is op P`) THEN
    ASM_SIMP_TAC[C_SEPTUPLE_MEM] THEN DISCH_THEN(MP_TAC o SPECL[`m:num`;`idx:A`;`x:A`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let set_model_nested_clause_theorems=[
 "C_SCLAUSE_INJ_MEM",C_SCLAUSE_INJ_MEM;
 "C_SCLAUSE_INDUCTION",C_SCLAUSE_INDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED CLAUSE VERIFIED] %s\n%!" name)set_model_nested_clause_theorems;;
