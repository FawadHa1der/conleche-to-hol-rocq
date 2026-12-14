(* StateC's exact memo separation and flush/eager control at extensional
   map values. Operational cache-hit/core correctness is a separate knot
   refinement; these definitions do not substitute a semantic oracle. *)
open Con_leche;;
open Source_lambda;;
let source_mode_memos_INDUCT,source_mode_memos_RECURSION = define_type
 "source_mode_memos = SourceModeMemos (kexpr->kexpr option) (kexpr->kexpr option) (kexpr->kexpr option) (kexpr->kexpr option) (kexpr->kexpr option) ((kexpr#kexpr)->bool option)";;
let SOURCE_MODE_MEMOS_EMPTY = new_definition
 `source_modeMemosEmpty=SourceModeMemos(\e. NONE)(\e. NONE)(\e. NONE)(\e. NONE)(\e. NONE)(\p. NONE)`;;
let source_cached_state_INDUCT,source_cached_state_RECURSION = define_type
 "source_cached_state = SourceCachedState ((kname#klevel list)->kexpr option) ((kname#klevel list)->kexpr option) ((kname#kname#klevel list)->kexpr option) source_mode_memos (klevel->klevel option) (klevel->bool option) ((klevel#klevel)->bool option) ((kexpr#kexpr list#num)->kexpr option) source_mode_memos";;
let SOURCE_CACHED_TYPES = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedTypes(SourceCachedState ty val rule active simp nz eqv inst eager)=ty`;;
let SOURCE_CACHED_VALUES = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedValues(SourceCachedState ty val rule active simp nz eqv inst eager)=val`;;
let SOURCE_CACHED_RULES = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedRules(SourceCachedState ty val rule active simp nz eqv inst eager)=rule`;;
let SOURCE_CACHED_ACTIVE = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedActive(SourceCachedState ty val rule active simp nz eqv inst eager)=active`;;
let SOURCE_CACHED_SIMP = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedSimp(SourceCachedState ty val rule active simp nz eqv inst eager)=simp`;;
let SOURCE_CACHED_NONZERO = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedNonzero(SourceCachedState ty val rule active simp nz eqv inst eager)=nz`;;
let SOURCE_CACHED_EQUIV = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedEquiv(SourceCachedState ty val rule active simp nz eqv inst eager)=eqv`;;
let SOURCE_CACHED_INST = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedInst(SourceCachedState ty val rule active simp nz eqv inst eager)=inst`;;
let SOURCE_CACHED_EAGER = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager. source_cachedEager(SourceCachedState ty val rule active simp nz eqv inst eager)=eager`;;
let SOURCE_CACHED_EMPTY = new_definition
 `source_cachedEmpty=SourceCachedState(\k. NONE)(\k. NONE)(\k. NONE)source_modeMemosEmpty
   (\l. NONE)(\l. NONE)(\p. NONE)(\p. NONE)source_modeMemosEmpty`;;
let SOURCE_CACHED_FLUSHED = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager.
   source_cachedFlushed(SourceCachedState ty val rule active simp nz eqv inst eager)=
   SourceCachedState(\k. NONE)(\k. NONE)(\k. NONE)source_modeMemosEmpty simp nz eqv(\p. NONE)source_modeMemosEmpty`;;
let SOURCE_CACHED_ENTER_EAGER = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager already.
   source_cachedEnterEager already(SourceCachedState ty val rule active simp nz eqv inst eager)=
   if already then(NONE,SourceCachedState ty val rule active simp nz eqv inst eager)
   else(SOME active,SourceCachedState ty val rule eager simp nz eqv inst source_modeMemosEmpty)`;;
let SOURCE_CACHED_LEAVE_EAGER = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager saved.
   source_cachedLeaveEager(SourceCachedState ty val rule active simp nz eqv inst eager)saved=
   match saved with NONE -> SourceCachedState ty val rule active simp nz eqv inst eager
    | SOME plain -> SourceCachedState ty val rule plain simp nz eqv inst active`;;
let SOURCE_CACHED_WITH_EAGER = new_definition
 `source_cachedWithEager mode (body:source_cached_state->source_error+(A#source_cached_state)) st=
   let entry=source_cachedEnterEager(source_eagerMode mode)st in
   match body(SND entry) with INL err -> INL err | INR(value,next) ->
    INR(value,source_cachedLeaveEager next(FST entry))`;;
let SOURCE_CACHED_FLUSH_RUN = new_definition
 `source_cachedFlush st=INR(T,source_cachedFlushed st):source_error+(bool#source_cached_state)`;;
let SOURCE_CACHED_FLUSH_LEVELS = prove
 (`!st. source_cachedSimp(source_cachedFlushed st)=source_cachedSimp st /\
   source_cachedNonzero(source_cachedFlushed st)=source_cachedNonzero st /\
   source_cachedEquiv(source_cachedFlushed st)=source_cachedEquiv st`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_FLUSHED;SOURCE_CACHED_SIMP;SOURCE_CACHED_NONZERO;SOURCE_CACHED_EQUIV]);;
let SOURCE_CACHED_FLUSH_ENV_MEMOS = prove
 (`!st. source_cachedTypes(source_cachedFlushed st)=(\k. NONE) /\
   source_cachedValues(source_cachedFlushed st)=(\k. NONE) /\
   source_cachedRules(source_cachedFlushed st)=(\k. NONE) /\
   source_cachedActive(source_cachedFlushed st)=source_modeMemosEmpty /\
   source_cachedInst(source_cachedFlushed st)=(\k. NONE) /\
   source_cachedEager(source_cachedFlushed st)=source_modeMemosEmpty`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_FLUSHED;SOURCE_CACHED_TYPES;SOURCE_CACHED_VALUES;SOURCE_CACHED_RULES;
    SOURCE_CACHED_ACTIVE;SOURCE_CACHED_INST;SOURCE_CACHED_EAGER]);;
let SOURCE_CACHED_FLUSH_IDEMPOTENT = prove
 (`!st. source_cachedFlushed(source_cachedFlushed st)=source_cachedFlushed st`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN REWRITE_TAC[SOURCE_CACHED_FLUSHED]);;
let SOURCE_CACHED_EAGER_NESTED = prove
 (`!st. source_cachedEnterEager T st=(NONE,st) /\ source_cachedLeaveEager st NONE=st`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN REWRITE_TAC[SOURCE_CACHED_ENTER_EAGER;SOURCE_CACHED_LEAVE_EAGER]);;
let SOURCE_CACHED_EAGER_ENTER = prove
 (`!st. FST(source_cachedEnterEager F st)=SOME(source_cachedActive st) /\
   source_cachedActive(SND(source_cachedEnterEager F st))=source_cachedEager st /\
   source_cachedEager(SND(source_cachedEnterEager F st))=source_modeMemosEmpty`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_ENTER_EAGER;SOURCE_CACHED_ACTIVE;SOURCE_CACHED_EAGER;FST;SND]);;
let SOURCE_CACHED_EAGER_LEAVE = prove
 (`!st plain. source_cachedActive(source_cachedLeaveEager st(SOME plain))=plain /\
   source_cachedEager(source_cachedLeaveEager st(SOME plain))=source_cachedActive st /\
   source_cachedTypes(source_cachedLeaveEager st(SOME plain))=source_cachedTypes st /\
   source_cachedInst(source_cachedLeaveEager st(SOME plain))=source_cachedInst st`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_LEAVE_EAGER;SOURCE_CACHED_ACTIVE;SOURCE_CACHED_EAGER;SOURCE_CACHED_TYPES;SOURCE_CACHED_INST]);;
let SOURCE_CACHED_EAGER_ROUNDTRIP = prove
 (`!st already. source_cachedLeaveEager(SND(source_cachedEnterEager already st))
    (FST(source_cachedEnterEager already st))=st`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_ENTER_EAGER] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[FST;SND;SOURCE_CACHED_LEAVE_EAGER]);;
let SOURCE_CACHED_WITH_EAGER_RUN = prove
 (`!mode body st value next. source_cachedWithEager mode body st=INR(value,next) <=>
   ?after. body(SND(source_cachedEnterEager(source_eagerMode mode)st))=INR(value,after) /\
    next=source_cachedLeaveEager after(FST(source_cachedEnterEager(source_eagerMode mode)st))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_WITH_EAGER;LET_DEF;LET_END_DEF] THEN
  (* Take the actual polymorphic body application from this goal. *)
  (fun (_,w as g) ->
    let call = find_term (fun tm ->
      let h,args = strip_comb tm in
      is_var h && length args = 1 && fst(dest_type(type_of tm)) = "sum") w in
    SPEC_TAC(call,genvar(type_of call)) g) THEN
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;distinctness "sum";injectivity "sum";PAIR_EQ;
    GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC EQ_SYM_EQ);;
let source_cached_control_theorems=[
 "SOURCE_CACHED_FLUSH_LEVELS",SOURCE_CACHED_FLUSH_LEVELS;
 "SOURCE_CACHED_FLUSH_ENV_MEMOS",SOURCE_CACHED_FLUSH_ENV_MEMOS;
 "SOURCE_CACHED_FLUSH_IDEMPOTENT",SOURCE_CACHED_FLUSH_IDEMPOTENT;
 "SOURCE_CACHED_EAGER_NESTED",SOURCE_CACHED_EAGER_NESTED;
 "SOURCE_CACHED_EAGER_ENTER",SOURCE_CACHED_EAGER_ENTER;
 "SOURCE_CACHED_EAGER_LEAVE",SOURCE_CACHED_EAGER_LEAVE;
 "SOURCE_CACHED_EAGER_ROUNDTRIP",SOURCE_CACHED_EAGER_ROUNDTRIP;
 "SOURCE_CACHED_WITH_EAGER_RUN",SOURCE_CACHED_WITH_EAGER_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CONTROL VERIFIED] %s\n%!" name)source_cached_control_theorems;;
