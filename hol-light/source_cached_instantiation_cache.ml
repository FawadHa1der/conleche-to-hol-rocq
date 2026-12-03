(* StateC.instListM, including its real persistent memo and capacity clear.
   This is the extensional-map operation. Matching a runtime HashMap's
   size to the finite key set remains a representation refinement. *)
open Con_leche;;
open Source_syntax;;
open Source_list_inst;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_calls;;
open Source_cached_level_operation;;
open Source_cached_constant_backing;;
let SOURCE_CACHED_INST_CAP = new_definition `source_cachedInstCap=32000000`;;
let SOURCE_CACHED_SET_INST = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager memo.
   source_cachedSetInst memo(SourceCachedState ty val rule active simp nz eqv inst eager)=
    SourceCachedState ty val rule active simp nz eqv memo eager`;;
let SOURCE_INST_MEMO_DOMAIN = new_definition
 `source_instMemoDomain(memo:(kexpr#kexpr list#num)->kexpr option)={key | ~(memo key=NONE)}`;;
let SOURCE_CACHED_INST_SIZE = new_definition
 `source_cachedInstSize st=CARD(source_instMemoDomain(source_cachedInst st))`;;
let SOURCE_CACHED_INST_LIST = new_definition
 `(source_cachedInstList e vs d st:source_error+(kexpr#source_cached_state))=
   if source_bvarBound e<=d then INR(e,st) else
    match source_cachedInst st(e,vs,d) with SOME value->INR(value,st) | NONE->
     let memo=source_cachedInst st in
     let emptied=source_cachedSetInst(\key. NONE)st in
     let kept=if CARD(source_instMemoDomain memo)<source_cachedInstCap then memo else (\key. NONE) in
     let value=source_instantiateList vs e d in
     INR(value,source_cachedSetInst(source_memoInsert(e,vs,d)value kept)emptied)`;;
let SOURCE_INST_WALK_CUT = prove
 (`!e replace count d.source_bvarBound e<=d ==> source_instWalk replace count e d=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BVARBOUND;MAX_LE]) THEN
  ASM_SIMP_TAC[SOURCE_INST_WALK;ARITH_RULE `SUC i<=d ==> i<d`] THEN
  ASM_MESON_TAC[ARITH_RULE `PRE b<=d ==> b<=SUC d`]);;
let SOURCE_INSTANTIATE_LIST_CUT = prove
 (`!vs e d.source_bvarBound e<=d ==> source_instantiateList vs e d=e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN
  ASM_MESON_TAC[SOURCE_INST_WALK_CUT]);;
let SOURCE_CACHED_SET_INST_FIELDS = prove
 (`!st memo.source_cachedInst(source_cachedSetInst memo st)=memo /\
   source_cachedTypes(source_cachedSetInst memo st)=source_cachedTypes st /\
   source_cachedValues(source_cachedSetInst memo st)=source_cachedValues st /\
   source_cachedRules(source_cachedSetInst memo st)=source_cachedRules st /\
   source_cachedActive(source_cachedSetInst memo st)=source_cachedActive st /\
   source_cachedSimp(source_cachedSetInst memo st)=source_cachedSimp st /\
   source_cachedNonzero(source_cachedSetInst memo st)=source_cachedNonzero st /\
   source_cachedEquiv(source_cachedSetInst memo st)=source_cachedEquiv st /\
   source_cachedEager(source_cachedSetInst memo st)=source_cachedEager st`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_SET_INST;SOURCE_CACHED_INST;SOURCE_CACHED_TYPES;SOURCE_CACHED_VALUES;
    SOURCE_CACHED_RULES;SOURCE_CACHED_ACTIVE;SOURCE_CACHED_SIMP;SOURCE_CACHED_NONZERO;
    SOURCE_CACHED_EQUIV;SOURCE_CACHED_EAGER]);;
let SOURCE_CACHED_SET_INST_OVERWRITE = prove
 (`!st before after.source_cachedSetInst after(source_cachedSetInst before st)=source_cachedSetInst after st`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN REWRITE_TAC[SOURCE_CACHED_SET_INST]);;
let SOURCE_CACHED_SET_INST_OK = prove
 (`!mode env st memo.source_cachedOK mode env st /\
   (!e vs d value.memo(e,vs,d)=SOME value ==> value=source_instantiateList vs e d) ==>
   source_cachedOK mode env(source_cachedSetInst memo st)`,
  REWRITE_TAC[SOURCE_CACHED_OK;SOURCE_CACHED_RESIDUE;SOURCE_CACHED_SET_INST_FIELDS] THEN MESON_TAC[]);;
let SOURCE_CACHED_INST_LIST_SUCCESS = prove
 (`!mode env st e vs d.source_cachedOK mode env st ==>
   ?next.source_cachedInstList e vs d st=INR(source_instantiateList vs e d,next) /\
    source_cachedOK mode env next`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CACHED_INST_LIST] THEN
  COND_CASES_TAC THENL
   [EXISTS_TAC `st:source_cached_state` THEN ASM_SIMP_TAC[SOURCE_INSTANTIATE_LIST_CUT];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedInst st(e,vs,d)`(cases "option")) THENL
   [REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_CACHED_SET_INST_OVERWRITE] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `source_cachedSetInst
      (source_memoInsert(e,vs,d)(source_instantiateList vs e d)
       (if CARD(source_instMemoDomain(source_cachedInst st))<source_cachedInstCap
        then source_cachedInst st else (\key. NONE)))st` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CACHED_SET_INST_OK THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MEMO_INSERT] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[distinctness "option";injectivity "option"] THEN
    ASM_MESON_TAC[SOURCE_CACHED_OK;PAIR_EQ];
    EXISTS_TAC `st:source_cached_state` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_OK]]);;
let SOURCE_CACHED_INST_LIST_EXACT = prove
 (`!mode env st e vs d value next.source_cachedOK mode env st /\
   source_cachedInstList e vs d st=INR(value,next) ==>
   value=source_instantiateList vs e d /\ source_cachedOK mode env next`,
  MESON_TAC[SOURCE_CACHED_INST_LIST_SUCCESS;injectivity "sum";PAIR_EQ]);;
let SOURCE_INST_MEMO_EMPTY_DOMAIN = prove
 (`source_instMemoDomain(\key:(kexpr#kexpr list#num). NONE)={}`,
  REWRITE_TAC[SOURCE_INST_MEMO_DOMAIN;EXTENSION;IN_ELIM_THM;NOT_IN_EMPTY]);;
let SOURCE_INST_MEMO_INSERT_DOMAIN = prove
 (`!key value memo.source_instMemoDomain(source_memoInsert key value memo)=key INSERT source_instMemoDomain memo`,
  REWRITE_TAC[SOURCE_INST_MEMO_DOMAIN;SOURCE_MEMO_INSERT;EXTENSION;IN_ELIM_THM;IN_INSERT] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN MESON_TAC[]);;
let SOURCE_CACHED_INST_LIST_FINITE = prove
 (`!st e vs d value next.FINITE(source_instMemoDomain(source_cachedInst st)) /\
   source_cachedInstList e vs d st=INR(value,next) ==>
   FINITE(source_instMemoDomain(source_cachedInst next))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INST_LIST] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THENL
   [MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedInst st(e,vs,d)`(cases "option")) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_CACHED_SET_INST_OVERWRITE;injectivity "sum";PAIR_EQ] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  MESON_TAC[SOURCE_CACHED_SET_INST_FIELDS;SOURCE_INST_MEMO_INSERT_DOMAIN;
    SOURCE_INST_MEMO_EMPTY_DOMAIN;FINITE_EMPTY;FINITE_INSERT]);;
let SOURCE_CACHED_INST_LIST_CAPACITY = prove
 (`!st e vs d value next.FINITE(source_instMemoDomain(source_cachedInst st)) /\
   source_cachedInstSize st<=source_cachedInstCap /\ source_cachedInstList e vs d st=INR(value,next) ==>
   source_cachedInstSize next<=source_cachedInstCap`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INST_LIST;SOURCE_CACHED_INST_SIZE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THENL
   [MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedInst st(e,vs,d)`(cases "option")) THENL
   [REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_CACHED_SET_INST_OVERWRITE] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_SET_INST_FIELDS;SOURCE_INST_MEMO_INSERT_DOMAIN;
      SOURCE_INST_MEMO_EMPTY_DOMAIN;CARD_CLAUSES;FINITE_EMPTY;NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[CARD_CLAUSES] THEN
    ASM_MESON_TAC[ARITH_RULE `n<cap ==> SUC n<=cap`;ARITH_RULE `n<cap ==> n<=cap`;
      SOURCE_CACHED_INST_CAP;ARITH_RULE `1<=32000000`];
    ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN MESON_TAC[]]);;
let SOURCE_CACHED_INST_EMPTY_FINITE = prove
 (`FINITE(source_instMemoDomain(source_cachedInst source_cachedEmpty)) /\
   source_cachedInstSize source_cachedEmpty<=source_cachedInstCap`,
  REWRITE_TAC[SOURCE_CACHED_EMPTY;SOURCE_CACHED_INST;SOURCE_CACHED_INST_SIZE;
    SOURCE_INST_MEMO_EMPTY_DOMAIN;FINITE_EMPTY;CARD_CLAUSES;LE_0]);;
let source_cached_instantiation_cache_theorems=[
 "SOURCE_INST_WALK_CUT",SOURCE_INST_WALK_CUT;
 "SOURCE_INSTANTIATE_LIST_CUT",SOURCE_INSTANTIATE_LIST_CUT;
 "SOURCE_CACHED_SET_INST_FIELDS",SOURCE_CACHED_SET_INST_FIELDS;
 "SOURCE_CACHED_SET_INST_OVERWRITE",SOURCE_CACHED_SET_INST_OVERWRITE;
 "SOURCE_CACHED_SET_INST_OK",SOURCE_CACHED_SET_INST_OK;
 "SOURCE_CACHED_INST_LIST_SUCCESS",SOURCE_CACHED_INST_LIST_SUCCESS;
 "SOURCE_CACHED_INST_LIST_EXACT",SOURCE_CACHED_INST_LIST_EXACT;
 "SOURCE_INST_MEMO_EMPTY_DOMAIN",SOURCE_INST_MEMO_EMPTY_DOMAIN;
 "SOURCE_INST_MEMO_INSERT_DOMAIN",SOURCE_INST_MEMO_INSERT_DOMAIN;
 "SOURCE_CACHED_INST_LIST_FINITE",SOURCE_CACHED_INST_LIST_FINITE;
 "SOURCE_CACHED_INST_LIST_CAPACITY",SOURCE_CACHED_INST_LIST_CAPACITY;
 "SOURCE_CACHED_INST_EMPTY_FINITE",SOURCE_CACHED_INST_EMPTY_FINITE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED INSTANTIATION CACHE VERIFIED] %s\n%!" name)source_cached_instantiation_cache_theorems;;
