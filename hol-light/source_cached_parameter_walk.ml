(* ExprOpsC.allLevelParamsDefinedXP: cutoff before each child, compound
   test before the exclusivity read, and ordered short-circuit descent. *)
open Con_leche;;
open Source_parameters;;
open Source_bool_dag_memo;;
open Source_cached_parameter_cutoff;;
let SOURCE_CACHED_PARAMS_WALK = new_recursive_definition expr_RECURSION
 `(!i exclusive key ps memo. source_cachedParamsWalk(EBVar i)exclusive key ps memo=(T,memo)) /\
  (!i ty exclusive key ps memo. source_cachedParamsWalk(EFVar i ty)exclusive key ps memo=
    source_paramsEnter ps exclusive key ty(source_cachedParamsWalk ty exclusive key ps)memo) /\
  (!u exclusive key ps memo. source_cachedParamsWalk(ESort u)exclusive key ps memo=(source_levelParams ps u,memo)) /\
  (!n us exclusive key ps memo. source_cachedParamsWalk(EConst n us)exclusive key ps memo=(ALL(source_levelParams ps)us,memo)) /\
  (!f a exclusive key ps memo. source_cachedParamsWalk(EApp f a)exclusive key ps memo=
    source_guardSequence
     (source_paramsEnter ps exclusive key f(source_cachedParamsWalk f exclusive key ps))
     (source_paramsEnter ps exclusive key a(source_cachedParamsWalk a exclusive key ps))memo) /\
  (!ty body exclusive key ps memo. source_cachedParamsWalk(ELam ty body)exclusive key ps memo=
    source_guardSequence
     (source_paramsEnter ps exclusive key ty(source_cachedParamsWalk ty exclusive key ps))
     (source_paramsEnter ps exclusive key body(source_cachedParamsWalk body exclusive key ps))memo) /\
  (!ty body exclusive key ps memo. source_cachedParamsWalk(EForall ty body)exclusive key ps memo=
    source_guardSequence
     (source_paramsEnter ps exclusive key ty(source_cachedParamsWalk ty exclusive key ps))
     (source_paramsEnter ps exclusive key body(source_cachedParamsWalk body exclusive key ps))memo) /\
  (!ty value body exclusive key ps memo. source_cachedParamsWalk(ELet ty value body)exclusive key ps memo=
    source_guardSequence
     (source_paramsEnter ps exclusive key ty(source_cachedParamsWalk ty exclusive key ps))
     (source_guardSequence
      (source_paramsEnter ps exclusive key value(source_cachedParamsWalk value exclusive key ps))
      (source_paramsEnter ps exclusive key body(source_cachedParamsWalk body exclusive key ps)))memo) /\
  (!l exclusive key ps memo. source_cachedParamsWalk(ELit l)exclusive key ps memo=(T,memo)) /\
  (!sn field sub exclusive key ps memo. source_cachedParamsWalk(EProj sn field sub)exclusive key ps memo=
    source_paramsEnter ps exclusive key sub(source_cachedParamsWalk sub exclusive key ps)memo)`;;
let SOURCE_CACHED_PARAMS_DEFINED = new_definition
 `source_cachedParamsDefined exclusive key ps e =
   if source_exprHasLP e then FST(source_cachedParamsWalk e exclusive key ps NONE) else T`;;
let SOURCE_CACHED_PARAMS_WALK_CORRECT = prove
 (`!e exclusive key ps memo.
   source_boolMemoGood(\node depth. source_exprParams ps node)memo ==>
   source_boolResultOK(\node depth. source_exprParams ps node)
    (source_exprParams ps e)(source_cachedParamsWalk e exclusive key ps memo)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_PARAMS_WALK;SOURCE_EXPR_PARAMS] THEN
  (fun ((asl,w)as goal)->
   let _,args=strip_comb w in let spec=List.hd args in
   ASM_MESON_TAC[ISPEC `ps:kname list` SOURCE_PARAMS_ENTER_CORRECT;
     ISPEC spec SOURCE_GUARD_SEQUENCE_CORRECT;ISPEC spec SOURCE_BOOL_RESULT_PAIR]goal));;
let SOURCE_CACHED_PARAMS_DEFINED_SPEC = prove
 (`!exclusive key ps e. source_cachedParamsDefined exclusive key ps e=source_exprParams ps e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PARAMS_DEFINED] THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL[`e:kexpr`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
      `ps:kname list`;`NONE:(num->(kexpr#num#bool)option)option`]SOURCE_CACHED_PARAMS_WALK_CORRECT) THEN
    REWRITE_TAC[SOURCE_BOOL_MEMO_EMPTY_GOOD;SOURCE_BOOL_RESULT_OK] THEN MESON_TAC[];
    ASM_MESON_TAC[SOURCE_EXPR_NO_LP_PARAMS]]);;
let source_cached_parameter_walk_theorems=[
 "SOURCE_CACHED_PARAMS_WALK_CORRECT",SOURCE_CACHED_PARAMS_WALK_CORRECT;
 "SOURCE_CACHED_PARAMS_DEFINED_SPEC",SOURCE_CACHED_PARAMS_DEFINED_SPEC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED PARAMETER WALK VERIFIED] %s\n%!" name)source_cached_parameter_walk_theorems;;
