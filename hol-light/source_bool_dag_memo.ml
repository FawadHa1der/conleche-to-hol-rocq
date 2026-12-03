(* ExprOpsC.MemoB's validated pointer-keyed Boolean memo. Keys may collide:
   a hit additionally checks the stored node and cursor. The key is read
   before descent; the result is inserted into the descent's returned map.
   Address/exclusivity observations are parameters, not semantic oracles. *)
open Con_leche;;
let SOURCE_BOOL_MEMO_LOOKUP = new_definition
 `source_boolMemoLookup (memo:(num->(kexpr#num#bool)option)option) key =
   match memo with NONE -> NONE | SOME table -> table key`;;
let SOURCE_BOOL_MEMO_INSERT = new_definition
 `source_boolMemoInsert key node depth value memo =
   let table=match memo with NONE -> (\k:num. NONE) | SOME old -> old in
   SOME(\k. if k=key then SOME(node,depth,value) else table k)`;;
let SOURCE_BOOL_MEMO_GOOD = new_definition
 `source_boolMemoGood (spec:kexpr->num->bool) memo <=>
   !key node depth value. source_boolMemoLookup memo key=SOME(node,depth,value) ==>
    value=spec node depth`;;
let SOURCE_BOOL_MEMO_HIT = new_definition
 `source_boolMemoHit node depth memo key =
   match source_boolMemoLookup memo key with NONE -> NONE
    | SOME entry -> if FST entry=node /\ FST(SND entry)=depth then SOME(SND(SND entry)) else NONE`;;
let SOURCE_BOOL_MEMO_SHARED = new_definition
 `source_boolMemoShared key node depth rec memo =
   let stamp=(key:kexpr->num->num)node depth in
   match source_boolMemoHit node depth memo stamp with
    SOME value -> (value,memo)
   | NONE -> let result=rec memo in
      (FST result,source_boolMemoInsert stamp node depth(FST result)(SND result))`;;
let SOURCE_BOOL_RESULT_OK = new_definition
 `source_boolResultOK spec value result <=> FST result=value /\ source_boolMemoGood spec(SND result)`;;
let SOURCE_BOOL_MEMO_EMPTY_GOOD = prove
 (`!spec. source_boolMemoGood spec NONE`,
  REWRITE_TAC[SOURCE_BOOL_MEMO_GOOD;SOURCE_BOOL_MEMO_LOOKUP;distinctness "option"]);;
let SOURCE_BOOL_RESULT_PAIR = prove
 (`!spec value memo. source_boolMemoGood spec memo ==>
   source_boolResultOK spec value(value,memo)`,
  SIMP_TAC[SOURCE_BOOL_RESULT_OK;FST;SND]);;
let SOURCE_BOOL_MEMO_INSERT_GOOD = prove
 (`!spec memo key node depth value. source_boolMemoGood spec memo /\ value=spec node depth ==>
   source_boolMemoGood spec(source_boolMemoInsert key node depth value memo)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BOOL_MEMO_GOOD;SOURCE_BOOL_MEMO_INSERT;
    SOURCE_BOOL_MEMO_LOOKUP;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `memo:(num->(kexpr#num#bool)option)option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BOOL_MEMO_LOOKUP] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";distinctness "option";PAIR_EQ] THEN
  ASM_MESON_TAC[]);;
let SOURCE_BOOL_MEMO_HIT_CORRECT = prove
 (`!spec memo key node depth value. source_boolMemoGood spec memo /\
   source_boolMemoHit node depth memo key=SOME value ==> value=spec node depth`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BOOL_MEMO_HIT] THEN
  STRUCT_CASES_TAC(ISPEC `source_boolMemoLookup memo key`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option";distinctness "option"] THEN
  MESON_TAC[SOURCE_BOOL_MEMO_GOOD;PAIR]);;
let SOURCE_BOOL_MEMO_SHARED_CORRECT = prove
 (`!spec key node depth rec memo. source_boolMemoGood spec memo /\
   source_boolResultOK spec(spec node depth)(rec memo) ==>
   source_boolResultOK spec(spec node depth)(source_boolMemoShared key node depth rec memo)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BOOL_MEMO_SHARED;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_boolMemoHit node depth memo((key:kexpr->num->num)node depth)`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BOOL_RESULT_OK;FST;SND] THEN
  ASM_MESON_TAC[SOURCE_BOOL_RESULT_OK;SOURCE_BOOL_MEMO_HIT_CORRECT;SOURCE_BOOL_MEMO_INSERT_GOOD]);;
let SOURCE_BOOL_MEMO_COLLISION_MISS = prove
 (`!memo key old cursor value node depth.
   source_boolMemoLookup memo key=SOME(old,cursor,value) /\
   (~(old=node) \/ ~(cursor=depth)) ==> source_boolMemoHit node depth memo key=NONE`,
  SIMP_TAC[SOURCE_BOOL_MEMO_HIT;FST;SND] THEN MESON_TAC[]);;
let SOURCE_GUARD_COMPOUND = new_recursive_definition expr_RECURSION
 `(!i. source_guardCompound(EBVar i)=F) /\
  (!i ty. source_guardCompound(EFVar i ty)=T) /\
  (!u. source_guardCompound(ESort u)=F) /\
  (!n us. source_guardCompound(EConst n us)=F) /\
  (!f a. source_guardCompound(EApp f a)=T) /\
  (!ty body. source_guardCompound(ELam ty body)=T) /\
  (!ty body. source_guardCompound(EForall ty body)=T) /\
  (!ty value body. source_guardCompound(ELet ty value body)=T) /\
  (!l. source_guardCompound(ELit l)=F) /\
  (!sn field sub. source_guardCompound(EProj sn field sub)=T)`;;
let SOURCE_GUARD_ENTER = new_definition
 `source_guardEnter exclusive key node rec memo =
   if ~source_guardCompound node \/ exclusive node then rec memo
   else source_boolMemoShared key node 0 rec memo`;;
let SOURCE_GUARD_SEQUENCE = new_definition
 `source_guardSequence first second memo =
   let head=first memo in if FST head then second(SND head) else head`;;
let SOURCE_GUARD_ENTER_CORRECT = prove
 (`!spec exclusive key node rec memo. source_boolMemoGood spec memo /\
   source_boolResultOK spec(spec node 0)(rec memo) ==>
   source_boolResultOK spec(spec node 0)(source_guardEnter exclusive key node rec memo)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GUARD_ENTER] THEN COND_CASES_TAC THEN
  MESON_TAC[SOURCE_BOOL_MEMO_SHARED_CORRECT]);;
let SOURCE_GUARD_SEQUENCE_CORRECT = prove
 (`!spec a b first second memo.
   source_boolResultOK spec a(first memo) /\
   (!next. source_boolMemoGood spec next ==> source_boolResultOK spec b(second next)) ==>
   source_boolResultOK spec(a /\ b)(source_guardSequence first second memo)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GUARD_SEQUENCE;LET_DEF;LET_END_DEF;SOURCE_BOOL_RESULT_OK] THEN
  STRIP_TAC THEN ASM_CASES_TAC `a:bool` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_bool_dag_memo_theorems=[
 "SOURCE_BOOL_MEMO_EMPTY_GOOD",SOURCE_BOOL_MEMO_EMPTY_GOOD;
 "SOURCE_BOOL_RESULT_PAIR",SOURCE_BOOL_RESULT_PAIR;
 "SOURCE_BOOL_MEMO_INSERT_GOOD",SOURCE_BOOL_MEMO_INSERT_GOOD;
 "SOURCE_BOOL_MEMO_HIT_CORRECT",SOURCE_BOOL_MEMO_HIT_CORRECT;
 "SOURCE_BOOL_MEMO_SHARED_CORRECT",SOURCE_BOOL_MEMO_SHARED_CORRECT;
 "SOURCE_BOOL_MEMO_COLLISION_MISS",SOURCE_BOOL_MEMO_COLLISION_MISS;
 "SOURCE_GUARD_ENTER_CORRECT",SOURCE_GUARD_ENTER_CORRECT;
 "SOURCE_GUARD_SEQUENCE_CORRECT",SOURCE_GUARD_SEQUENCE_CORRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BOOL DAG MEMO VERIFIED] %s\n%!" name)source_bool_dag_memo_theorems;;
