(* StateC.isEquivLM at extensional map values: equal-input bypass,
   persistent hit, left then right simplify probes, and the ordered
   comparison cascade. Undecided comparisons are never cached. *)
open Con_leche;;
open Source_cached_control;;
open Source_cached_invariant;;
open Level_compare;;
open Level_zeroness;;
let SOURCE_MEMO_BACKED = new_definition
 `source_memoBacked (P:A->B->bool) memo <=> !key value. memo key=SOME value ==> P key value`;;
let SOURCE_MEMO_INSERT = new_definition
 `source_memoInsert (key:A) (value:B) memo = (\query. if query=key then SOME value else memo query)`;;
let SOURCE_MEMO_INSERT_BACKED = prove
 (`!P:A->B->bool. !memo key value. source_memoBacked P memo /\ P key value ==>
   source_memoBacked P(source_memoInsert key value memo)`,
  REWRITE_TAC[SOURCE_MEMO_BACKED;SOURCE_MEMO_INSERT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[injectivity "option"] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_ACCEPT_TAC]);;
let SOURCE_MEMO_EMPTY_BACKED = prove
 (`!P:A->B->bool. source_memoBacked P(\key. NONE)`,
  REWRITE_TAC[SOURCE_MEMO_BACKED;distinctness "option"]);;
let SOURCE_CACHED_SIMPLIFY_MAP = new_definition
 `source_cachedSimplifyMap u memo = match memo u with
    SOME value -> (value,memo)
   | NONE -> let value=uc_simplify u in (value,source_memoInsert u value memo)`;;
let SOURCE_CACHED_LEVEL_UPDATE = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager simp' eqv'.
  source_cachedLevelUpdate simp' eqv'(SourceCachedState ty val rule active simp nz eqv inst eager)=
   SourceCachedState ty val rule active simp' nz eqv' inst eager`;;
let SOURCE_CACHED_EQUIV_RESULT = new_definition
 `source_cachedEquivResult (l:klevel) (r:klevel) left right =
   if left=right then SOME T else
    uc_and(uc_leqCore 10000 left right 0 0)(\unused. uc_leqCore 10000 right left 0 0)`;;
let SOURCE_CACHED_EQUIV_M = new_definition
 `source_cachedEquivM l r st =
   if l=r then INR(SOME T,st) else
    match source_cachedEquiv st(l,r) with
      SOME value -> INR(SOME value,st)
     | NONE ->
       let first=source_cachedSimplifyMap l(source_cachedSimp st) in
       let second=source_cachedSimplifyMap r(SND first) in
       let answer=source_cachedEquivResult l r(FST first)(FST second) in
       let eqv=match answer with NONE -> source_cachedEquiv st
         | SOME value -> source_memoInsert(l,r)value(source_cachedEquiv st) in
       INR(answer,source_cachedLevelUpdate(SND second)eqv st):
         source_error+((bool option)#source_cached_state)`;;
let SOURCE_CACHED_SIMPLIFY_MAP_CORRECT = prove
 (`!u memo. source_memoBacked(\key value. value=uc_simplify key)memo ==>
   FST(source_cachedSimplifyMap u memo)=uc_simplify u /\
   source_memoBacked(\key value. value=uc_simplify key)(SND(source_cachedSimplifyMap u memo))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CACHED_SIMPLIFY_MAP] THEN
  MP_TAC(ISPEC `(memo:klevel->klevel option)u`(cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;FST;SND] THENL
   [MATCH_MP_TAC SOURCE_MEMO_INSERT_BACKED THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_MEMO_BACKED]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_CACHED_EQUIV_RESULT_CORRECT = prove
 (`!l r. ~(l=r) ==>
   source_cachedEquivResult l r(uc_simplify l)(uc_simplify r)=uc_equiv l r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_EQUIV_RESULT;UC_EQUIV;UC_LEQ]);;
let SOURCE_CACHED_LEVEL_UPDATE_OK = prove
 (`!mode env st simp eqv. source_cachedOK mode env st /\
   source_memoBacked(\u v. v=uc_simplify u)simp /\
   source_memoBacked(\p b. uc_equiv(FST p)(SND p)=SOME b)eqv ==>
   source_cachedOK mode env(source_cachedLevelUpdate simp eqv st)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`st:source_cached_state`,`st:source_cached_state`) THEN
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_OK;SOURCE_CACHED_RESIDUE;SOURCE_CACHED_LEVEL_UPDATE;
    SOURCE_CACHED_TYPES;SOURCE_CACHED_VALUES;SOURCE_CACHED_RULES;SOURCE_CACHED_ACTIVE;
    SOURCE_CACHED_SIMP;SOURCE_CACHED_NONZERO;SOURCE_CACHED_EQUIV;SOURCE_CACHED_INST;
    SOURCE_CACHED_EAGER;SOURCE_MEMO_BACKED;FORALL_PAIR_THM;FST;SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_CACHED_EQUIV_M_CORRECT = prove
 (`!mode env l r st answer next. source_cachedOK mode env st /\
   source_cachedEquivM l r st=INR(answer,next) ==>
   answer=uc_equiv l r /\ source_cachedOK mode env next`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[SOURCE_CACHED_EQUIV_M] THEN ASM_CASES_TAC `l:klevel=r` THENL
   [ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ;UC_EQUIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP SOURCE_CACHED_OK_RESIDUE th)) THEN
  REWRITE_TAC[SOURCE_CACHED_RESIDUE] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_cachedEquiv st(l,r)`(cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN `source_memoBacked(\u v. v=uc_simplify u)(source_cachedSimp st) /\
    source_memoBacked(\p b. uc_equiv(FST p)(SND p)=SOME b)(source_cachedEquiv st)`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_MEMO_BACKED;FORALL_PAIR_THM;FST;SND] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`l:klevel`;`source_cachedSimp st`]SOURCE_CACHED_SIMPLIFY_MAP_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:klevel`;`SND(source_cachedSimplifyMap l(source_cachedSimp st))`]
    SOURCE_CACHED_SIMPLIFY_MAP_CORRECT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP SOURCE_CACHED_EQUIV_RESULT_CORRECT th)) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(ISPEC `uc_equiv l r`(cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CACHED_LEVEL_UPDATE_OK THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_MEMO_INSERT_BACKED THEN
  ASM_REWRITE_TAC[FST;SND]);;
let source_cached_level_operation_theorems=[
 "SOURCE_MEMO_INSERT_BACKED",SOURCE_MEMO_INSERT_BACKED;
 "SOURCE_MEMO_EMPTY_BACKED",SOURCE_MEMO_EMPTY_BACKED;
 "SOURCE_CACHED_SIMPLIFY_MAP_CORRECT",SOURCE_CACHED_SIMPLIFY_MAP_CORRECT;
 "SOURCE_CACHED_EQUIV_RESULT_CORRECT",SOURCE_CACHED_EQUIV_RESULT_CORRECT;
 "SOURCE_CACHED_LEVEL_UPDATE_OK",SOURCE_CACHED_LEVEL_UPDATE_OK;
 "SOURCE_CACHED_EQUIV_M_CORRECT",SOURCE_CACHED_EQUIV_M_CORRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED LEVEL OPERATION VERIFIED] %s\n%!" name)source_cached_level_operation_theorems;;
