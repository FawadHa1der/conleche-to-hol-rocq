(* ExprOpsC's expression-valued memo validates both node and cursor.
   A miss records the rebuild in the returned memo under the original
   key. No address uniqueness or collision-freedom premise is needed. *)
open Con_leche;;
let SOURCE_EXPR_MEMO_LOOKUP = new_definition
 `source_exprMemoLookup (memo:(num->(kexpr#num#kexpr)option)option) key=
   match memo with NONE -> NONE | SOME table -> table key`;;
let SOURCE_EXPR_MEMO_INSERT = new_definition
 `source_exprMemoInsert key node depth value memo=
   let table=match memo with NONE -> (\k:num.NONE) | SOME old -> old in
   SOME(\k.if k=key then SOME(node,depth,value) else table k)`;;
let SOURCE_EXPR_MEMO_GOOD = new_definition
 `source_exprMemoGood (spec:kexpr->num->kexpr)memo <=>
   !key node depth value.source_exprMemoLookup memo key=SOME(node,depth,value) ==> value=spec node depth`;;
let SOURCE_EXPR_MEMO_HIT = new_definition
 `source_exprMemoHit node depth memo key=
   match source_exprMemoLookup memo key with NONE -> NONE
    | SOME entry -> if FST entry=node /\ FST(SND entry)=depth then SOME(SND(SND entry)) else NONE`;;
let SOURCE_EXPR_MEMO_SHARED = new_definition
 `source_exprMemoShared key node depth rec memo=
   let stamp=(key:kexpr->num->num)node depth in
   match source_exprMemoHit node depth memo stamp with SOME value -> (value,memo)
    | NONE -> let result=rec memo in
      (FST result,source_exprMemoInsert stamp node depth(FST result)(SND result))`;;
let SOURCE_EXPR_RESULT_OK = new_definition
 `source_exprResultOK spec value result <=> FST result=value /\ source_exprMemoGood spec(SND result)`;;
let SOURCE_EXPR_MEMO_EMPTY_GOOD = prove
 (`!spec.source_exprMemoGood spec NONE`,
  REWRITE_TAC[SOURCE_EXPR_MEMO_GOOD;SOURCE_EXPR_MEMO_LOOKUP;distinctness "option"]);;
let SOURCE_EXPR_RESULT_PAIR = prove
 (`!spec value memo.source_exprMemoGood spec memo ==> source_exprResultOK spec value(value,memo)`,
  SIMP_TAC[SOURCE_EXPR_RESULT_OK;FST;SND]);;
let SOURCE_EXPR_MEMO_INSERT_GOOD = prove
 (`!spec memo key node depth value.source_exprMemoGood spec memo /\ value=spec node depth ==>
   source_exprMemoGood spec(source_exprMemoInsert key node depth value memo)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_EXPR_MEMO_GOOD;SOURCE_EXPR_MEMO_INSERT;
   SOURCE_EXPR_MEMO_LOOKUP;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `memo:(num->(kexpr#num#kexpr)option)option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_EXPR_MEMO_LOOKUP] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";distinctness "option";PAIR_EQ] THEN ASM_MESON_TAC[]);;
let SOURCE_EXPR_MEMO_HIT_CORRECT = prove
 (`!spec memo key node depth value.source_exprMemoGood spec memo /\
   source_exprMemoHit node depth memo key=SOME value ==> value=spec node depth`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_EXPR_MEMO_HIT] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `entry:kexpr#num#kexpr` ASSUME_TAC)
    (ISPEC `source_exprMemoLookup memo key` (cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option";distinctness "option"] THEN
  ASM_MESON_TAC[SOURCE_EXPR_MEMO_GOOD;PAIR]);;
let SOURCE_EXPR_MEMO_SHARED_CORRECT = prove
 (`!spec key node depth rec memo.source_exprMemoGood spec memo /\
   source_exprResultOK spec(spec node depth)(rec memo) ==>
   source_exprResultOK spec(spec node depth)(source_exprMemoShared key node depth rec memo)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_EXPR_MEMO_SHARED;LET_DEF;LET_END_DEF] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:kexpr` ASSUME_TAC)
    (ISPEC `source_exprMemoHit node depth memo((key:kexpr->num->num)node depth)` (cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_EXPR_RESULT_OK;FST;SND] THEN
  ASM_MESON_TAC[SOURCE_EXPR_RESULT_OK;SOURCE_EXPR_MEMO_HIT_CORRECT;SOURCE_EXPR_MEMO_INSERT_GOOD]);;
let SOURCE_EXPR_MEMO_COLLISION_MISS = prove
 (`!memo key old cursor value node depth.
   source_exprMemoLookup memo key=SOME(old,cursor,value) /\
   (~(old=node) \/ ~(cursor=depth)) ==> source_exprMemoHit node depth memo key=NONE`,
  SIMP_TAC[SOURCE_EXPR_MEMO_HIT;FST;SND] THEN MESON_TAC[]);;
let SOURCE_EXPR_COMPOUND = new_recursive_definition expr_RECURSION
 `(!i.source_exprCompound(EBVar i)=F) /\
  (!i ty.source_exprCompound(EFVar i ty)=F) /\
  (!u.source_exprCompound(ESort u)=F) /\
  (!n us.source_exprCompound(EConst n us)=F) /\
  (!f a.source_exprCompound(EApp f a)=T) /\
  (!ty body.source_exprCompound(ELam ty body)=T) /\
  (!ty body.source_exprCompound(EForall ty body)=T) /\
  (!ty value body.source_exprCompound(ELet ty value body)=T) /\
  (!l.source_exprCompound(ELit l)=F) /\
  (!sn field sub.source_exprCompound(EProj sn field sub)=T)`;;
let SOURCE_EXPR_REBUILD_ONE = new_definition
 `source_exprRebuildOne ctor first memo=
   let a=first memo in ((ctor:kexpr->kexpr)(FST a),SND a)`;;
let SOURCE_EXPR_REBUILD_TWO = new_definition
 `source_exprRebuildTwo ctor first second memo=
   let a=first memo in let b=second(SND a) in ((ctor:kexpr->kexpr->kexpr)(FST a)(FST b),SND b)`;;
let SOURCE_EXPR_REBUILD_THREE = new_definition
 `source_exprRebuildThree ctor first second third memo=
   let a=first memo in let b=second(SND a) in let c=third(SND b) in
   ((ctor:kexpr->kexpr->kexpr->kexpr)(FST a)(FST b)(FST c),SND c)`;;
let SOURCE_EXPR_REBUILD_ONE_CORRECT = prove
 (`!spec a ctor first memo.source_exprResultOK spec a(first memo) ==>
   source_exprResultOK spec(ctor a)(source_exprRebuildOne ctor first memo)`,
  REWRITE_TAC[SOURCE_EXPR_REBUILD_ONE;LET_DEF;LET_END_DEF;SOURCE_EXPR_RESULT_OK;FST;SND] THEN MESON_TAC[]);;
let SOURCE_EXPR_REBUILD_TWO_CORRECT = prove
 (`!spec a b ctor first second memo.
   source_exprResultOK spec a(first memo) /\
   (!next.source_exprMemoGood spec next ==> source_exprResultOK spec b(second next)) ==>
   source_exprResultOK spec(ctor a b)(source_exprRebuildTwo ctor first second memo)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_EXPR_REBUILD_TWO;LET_DEF;LET_END_DEF;
   SOURCE_EXPR_RESULT_OK;FST;SND] THEN MESON_TAC[]);;
let SOURCE_EXPR_REBUILD_THREE_CORRECT = prove
 (`!spec a b c ctor first second third memo.
   source_exprResultOK spec a(first memo) /\
   (!next.source_exprMemoGood spec next ==> source_exprResultOK spec b(second next)) /\
   (!next.source_exprMemoGood spec next ==> source_exprResultOK spec c(third next)) ==>
   source_exprResultOK spec(ctor a b c)(source_exprRebuildThree ctor first second third memo)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_EXPR_REBUILD_THREE;LET_DEF;LET_END_DEF;
   SOURCE_EXPR_RESULT_OK;FST;SND] THEN MESON_TAC[]);;
let source_expr_dag_memo_theorems=[
 "SOURCE_EXPR_MEMO_EMPTY_GOOD",SOURCE_EXPR_MEMO_EMPTY_GOOD;
 "SOURCE_EXPR_RESULT_PAIR",SOURCE_EXPR_RESULT_PAIR;
 "SOURCE_EXPR_MEMO_INSERT_GOOD",SOURCE_EXPR_MEMO_INSERT_GOOD;
 "SOURCE_EXPR_MEMO_HIT_CORRECT",SOURCE_EXPR_MEMO_HIT_CORRECT;
 "SOURCE_EXPR_MEMO_SHARED_CORRECT",SOURCE_EXPR_MEMO_SHARED_CORRECT;
 "SOURCE_EXPR_MEMO_COLLISION_MISS",SOURCE_EXPR_MEMO_COLLISION_MISS;
 "SOURCE_EXPR_REBUILD_ONE_CORRECT",SOURCE_EXPR_REBUILD_ONE_CORRECT;
 "SOURCE_EXPR_REBUILD_TWO_CORRECT",SOURCE_EXPR_REBUILD_TWO_CORRECT;
 "SOURCE_EXPR_REBUILD_THREE_CORRECT",SOURCE_EXPR_REBUILD_THREE_CORRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE EXPR DAG MEMO VERIFIED] %s\n%!" name)source_expr_dag_memo_theorems;;
