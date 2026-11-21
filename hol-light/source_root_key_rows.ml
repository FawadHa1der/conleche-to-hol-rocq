(* The executed outer root loop retains the cache invariant and the
   exact constructor/output alignment supplied by each constructor run. *)
open Con_leche;;
open Source_constructor_key_rows;;
open Source_nest_root;;
let SOURCE_NEST_ROOT_KEY_ROWS = prove
 (`!css K C r env ctx holes st outs st'.
   source_keysAll K st /\
   (!cs before os after. MEM cs css /\ source_keysAll K before /\
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
     (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs before=INR(os,after) ==>
    source_keysAll K after /\ ALL2 C cs os) /\
   source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   source_keysAll K st' /\ ALL2(ALL2 C)css outs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN(SUBST1_TAC o SYM)))) THEN ASM_REWRITE_TAC[ALL2];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "root_tail") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2(LABEL_TAC "row_step")(LABEL_TAC "root_run"))) THEN
  USE_THEN "root_run" MP_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(source_nest_kind list#kexpr)list#source_nest_state`
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `x':((source_nest_kind list#kexpr)list)list#source_nest_state`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN(SUBST1_TAC o SYM)))))) THEN
  SUBGOAL_THEN `source_keysAll K(SND(x:(source_nest_kind list#kexpr)list#source_nest_state)) /\
   ALL2 C(h:(constant_val#num)list)(FST x)` STRIP_ASSUME_TAC THENL
   [USE_THEN "row_step" MATCH_MP_TAC THEN EXISTS_TAC `st:source_nest_state` THEN
    ASM_REWRITE_TAC[MEM;PAIR];ALL_TAC] THEN
  USE_THEN "root_tail"(MP_TAC o SPECL[`K:source_nest_key->bool`;
   `C:(constant_val#num)->(source_nest_kind list#kexpr)->bool`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `holes:kexpr list`;`SND(x:(source_nest_kind list#kexpr)list#source_nest_state)`;
   `FST(x':((source_nest_kind list#kexpr)list)list#source_nest_state)`;
   `SND(x':((source_nest_kind list#kexpr)list)list#source_nest_state)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIR] THEN MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`before:source_nest_state`;
     `os:(source_nest_kind list#kexpr)list`;`after:source_nest_state`] THEN STRIP_TAC THEN
    USE_THEN "row_step" MATCH_MP_TAC THEN EXISTS_TAC `before:source_nest_state` THEN ASM_REWRITE_TAC[MEM];
    ASM_REWRITE_TAC[ALL2] THEN MESON_TAC[]]);;
let source_root_key_rows_theorems=["SOURCE_NEST_ROOT_KEY_ROWS",SOURCE_NEST_ROOT_KEY_ROWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT KEY ROWS VERIFIED] %s\n%!" name)source_root_key_rows_theorems;;
