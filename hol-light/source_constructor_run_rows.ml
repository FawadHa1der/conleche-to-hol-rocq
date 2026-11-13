(* Every returned root and constructor row retains the exact successful
   source call that produced it, including its intermediate state. *)
open Con_leche;;
open Source_former_context_transfer;;
let SOURCE_NEST_ROOT_CALLS = prove
 (`!css r env ctx holes st outs st'. source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   ALL2(\cs os. ?s s'. source_nestCtors ctx r env
     (\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
     (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs s=INR(os,s'))css outs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum";PAIR_EQ] THEN MESON_TAC[ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(source_nest_kind list#kexpr)list#source_nest_state`
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `qs:((source_nest_kind list#kexpr)list)list#source_nest_state` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `outs=CONS(FST(q:(source_nest_kind list#kexpr)list#source_nest_state))
    (FST(qs:((source_nest_kind list#kexpr)list)list#source_nest_state))` SUBST1_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN REWRITE_TAC[ALL2] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`SND(q:(source_nest_kind list#kexpr)list#source_nest_state)`] THEN ASM_REWRITE_TAC[PAIR];
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
      `SND(q:(source_nest_kind list#kexpr)list#source_nest_state)`;
      `FST(qs:((source_nest_kind list#kexpr)list)list#source_nest_state)`;
      `SND(qs:((source_nest_kind list#kexpr)list)list#source_nest_state)`]) THEN ASM_REWRITE_TAC[PAIR]]);;
let SOURCE_NEST_CTORS_CALLS = prove
 (`!cs ctx r env rec prog hi us ds names holes st outs st'.
   source_nestCtors ctx r env rec prog hi us ds names holes cs st=INR(outs,st') ==>
   ALL2(\c q. ?rest s qs s'. source_nestCtors ctx r env rec prog hi us ds names holes(CONS c rest)s=INR(CONS q qs,s'))cs outs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_CTORS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `q:source_nest_kind list#kexpr`
    (X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list` SUBST1_TAC))(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THENL
   [DISCH_TAC THEN MP_TAC(SPECL[`CONS(h:constant_val#num)t`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
      `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
      `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
      `st:source_nest_state`;`[]:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTORS_LENGTH) THEN
    ASM_REWRITE_TAC[LENGTH;NOT_SUC];ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ALL2] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC[`t:(constant_val#num)list`;`st:source_nest_state`;`qs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `?next. source_nestCtors ctx r env rec prog hi us ds names holes t next=INR(qs,st')`
      (X_CHOOSE_THEN `next:source_nest_state` ASSUME_TAC) THENL
     [MATCH_MP_TAC SOURCE_NEST_CTORS_TAIL_RUN THEN MAP_EVERY EXISTS_TAC[`h:constant_val#num`;`st:source_nest_state`;`q:source_nest_kind list#kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
      `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
      `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
      `next:source_nest_state`;`qs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]) THEN ASM_REWRITE_TAC[]]);;
let source_constructor_run_rows_theorems=[
 "SOURCE_NEST_ROOT_CALLS",SOURCE_NEST_ROOT_CALLS;
 "SOURCE_NEST_CTORS_CALLS",SOURCE_NEST_CTORS_CALLS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR RUN ROWS VERIFIED] %s\n%!" name)source_constructor_run_rows_theorems;;
