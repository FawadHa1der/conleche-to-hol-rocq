(* StateC.constsResolveFXP: compound-child exclusivity, validated memo
   probes, ordered short-circuit descent, and no cutoff. Arbitrary key
   collisions are safe because the stored node/cursor are checked. *)
open Con_leche;;
open Source_bool_dag_memo;;
open Source_indexed_env;;
open Source_declaration_checks;;
let SOURCE_INDEXED_RESOLVED = new_definition
 `source_indexedResolved fe name <=> ~(source_indexedFind fe name=NONE)`;;
let SOURCE_INDEXED_CONSTS_RESOLVE = new_recursive_definition expr_RECURSION
 `(!fe i. source_indexedConstsResolve fe(EBVar i)=T) /\
  (!fe i ty. source_indexedConstsResolve fe(EFVar i ty)=source_indexedConstsResolve fe ty) /\
  (!fe u. source_indexedConstsResolve fe(ESort u)=T) /\
  (!fe n us. source_indexedConstsResolve fe(EConst n us)=source_indexedResolved fe n) /\
  (!fe f a. source_indexedConstsResolve fe(EApp f a) <=> source_indexedConstsResolve fe f /\ source_indexedConstsResolve fe a) /\
  (!fe ty body. source_indexedConstsResolve fe(ELam ty body) <=> source_indexedConstsResolve fe ty /\ source_indexedConstsResolve fe body) /\
  (!fe ty body. source_indexedConstsResolve fe(EForall ty body) <=> source_indexedConstsResolve fe ty /\ source_indexedConstsResolve fe body) /\
  (!fe ty value body. source_indexedConstsResolve fe(ELet ty value body) <=> source_indexedConstsResolve fe ty /\
    source_indexedConstsResolve fe value /\ source_indexedConstsResolve fe body) /\
  (!fe l. source_indexedConstsResolve fe(ELit l) <=> ALL(source_indexedResolved fe)(source_literalNames l)) /\
  (!fe sn field sub. source_indexedConstsResolve fe(EProj sn field sub) <=> source_indexedResolved fe sn /\ source_indexedConstsResolve fe sub)`;;
let SOURCE_CACHED_RESOLVE_WALK = new_recursive_definition expr_RECURSION
 `(!i exclusive key fe memo. source_cachedResolveWalk(EBVar i)exclusive key fe memo=(T,memo)) /\
  (!i ty exclusive key fe memo. source_cachedResolveWalk(EFVar i ty)exclusive key fe memo=
    source_guardEnter exclusive key ty(source_cachedResolveWalk ty exclusive key fe)memo) /\
  (!u exclusive key fe memo. source_cachedResolveWalk(ESort u)exclusive key fe memo=(T,memo)) /\
  (!n us exclusive key fe memo. source_cachedResolveWalk(EConst n us)exclusive key fe memo=(source_indexedResolved fe n,memo)) /\
  (!f a exclusive key fe memo. source_cachedResolveWalk(EApp f a)exclusive key fe memo=
    source_guardSequence
     (source_guardEnter exclusive key f(source_cachedResolveWalk f exclusive key fe))
     (source_guardEnter exclusive key a(source_cachedResolveWalk a exclusive key fe))memo) /\
  (!ty body exclusive key fe memo. source_cachedResolveWalk(ELam ty body)exclusive key fe memo=
    source_guardSequence
     (source_guardEnter exclusive key ty(source_cachedResolveWalk ty exclusive key fe))
     (source_guardEnter exclusive key body(source_cachedResolveWalk body exclusive key fe))memo) /\
  (!ty body exclusive key fe memo. source_cachedResolveWalk(EForall ty body)exclusive key fe memo=
    source_guardSequence
     (source_guardEnter exclusive key ty(source_cachedResolveWalk ty exclusive key fe))
     (source_guardEnter exclusive key body(source_cachedResolveWalk body exclusive key fe))memo) /\
  (!ty value body exclusive key fe memo. source_cachedResolveWalk(ELet ty value body)exclusive key fe memo=
    source_guardSequence
     (source_guardEnter exclusive key ty(source_cachedResolveWalk ty exclusive key fe))
     (source_guardSequence
      (source_guardEnter exclusive key value(source_cachedResolveWalk value exclusive key fe))
      (source_guardEnter exclusive key body(source_cachedResolveWalk body exclusive key fe)))memo) /\
  (!l exclusive key fe memo. source_cachedResolveWalk(ELit l)exclusive key fe memo=
    (ALL(source_indexedResolved fe)(source_literalNames l),memo)) /\
  (!sn field sub exclusive key fe memo. source_cachedResolveWalk(EProj sn field sub)exclusive key fe memo=
    if source_indexedResolved fe sn then source_guardEnter exclusive key sub(source_cachedResolveWalk sub exclusive key fe)memo
    else(F,memo))`;;
let SOURCE_CACHED_CONSTS_RESOLVE = new_definition
 `source_cachedConstsResolve exclusive key fe e = FST(source_cachedResolveWalk e exclusive key fe NONE)`;;
let SOURCE_INDEXED_CONSTS_RESOLVE_EQ = prove
 (`!e fe env. (!name. source_indexedFind fe name=Env_find env name) ==>
   (source_indexedConstsResolve fe e <=> source_constsResolve env e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INDEXED_CONSTS_RESOLVE;SOURCE_CONSTS_RESOLVE;
    SOURCE_INDEXED_RESOLVED;SOURCE_RESOLVED;GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_RESOLVE_WALK_CORRECT = prove
 (`!e exclusive key fe memo.
   source_boolMemoGood(\node depth. source_indexedConstsResolve fe node)memo ==>
   source_boolResultOK(\node depth. source_indexedConstsResolve fe node)
    (source_indexedConstsResolve fe e)(source_cachedResolveWalk e exclusive key fe memo)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_RESOLVE_WALK;SOURCE_INDEXED_CONSTS_RESOLVE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  (fun ((asl,w)as goal)->
   let _,args=strip_comb w in let spec=List.hd args in
   ASM_MESON_TAC[BETA_RULE(ISPEC spec SOURCE_GUARD_ENTER_CORRECT);
     ISPEC spec SOURCE_GUARD_SEQUENCE_CORRECT;ISPEC spec SOURCE_BOOL_RESULT_PAIR]goal));;
let SOURCE_CACHED_CONSTS_RESOLVE_SPEC = prove
 (`!exclusive key fe e.
   source_cachedConstsResolve exclusive key fe e=source_indexedConstsResolve fe e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CONSTS_RESOLVE] THEN
  MP_TAC(SPECL[`e:kexpr`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
    `fe:source_indexed_env`;`NONE:(num->(kexpr#num#bool)option)option`]SOURCE_CACHED_RESOLVE_WALK_CORRECT) THEN
  REWRITE_TAC[SOURCE_BOOL_MEMO_EMPTY_GOOD;SOURCE_BOOL_RESULT_OK] THEN MESON_TAC[]);;
let SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT = prove
 (`!exclusive key fe env e. (!name. source_indexedFind fe name=Env_find env name) ==>
   (source_cachedConstsResolve exclusive key fe e <=> source_constsResolve env e)`,
  MESON_TAC[SOURCE_CACHED_CONSTS_RESOLVE_SPEC;SOURCE_INDEXED_CONSTS_RESOLVE_EQ]);;
let source_cached_resolution_walk_theorems=[
 "SOURCE_INDEXED_CONSTS_RESOLVE_EQ",SOURCE_INDEXED_CONSTS_RESOLVE_EQ;
 "SOURCE_CACHED_RESOLVE_WALK_CORRECT",SOURCE_CACHED_RESOLVE_WALK_CORRECT;
 "SOURCE_CACHED_CONSTS_RESOLVE_SPEC",SOURCE_CACHED_CONSTS_RESOLVE_SPEC;
 "SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT",SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED RESOLUTION WALK VERIFIED] %s\n%!" name)source_cached_resolution_walk_theorems;;
