(* The actual positivity root loop preserves the constructor-record relation
   across every mutual member. No semantic normalizer hypothesis is used. *)
open Con_leche;;
open Source_constructor_closed_list;;
let SOURCE_RAW_NONRECURSIVE_ROOT_CLOSED = prove
 (`!css ctx r env holes block st outs st'.
   source_callsShift env r /\ source_callsFrames env r /\ ~source_blockRawRec block /\
   (!cs c. MEM cs css /\ MEM c cs ==>
     (?ms. MEM ms(source_bs_members block) /\ MEM c(source_ms_ctors ms)) /\
      source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_ctxNames ctx=source_memberNames block /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\ LENGTH(source_memberNames block)=LENGTH holes /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))css outs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `source_nestRoot r env ctx holes [] st=INR(outs,st')` THEN
    REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN ASM_MESON_TAC[ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestRoot r env ctx holes(CONS h t)st=INR(outs,st')` THEN
  REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(source_nest_kind list#kexpr)list#source_nest_state`
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `qs:((source_nest_kind list#kexpr)list)list#source_nest_state` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `outs=CONS(FST(q:(source_nest_kind list#kexpr)list#source_nest_state))
    (FST(qs:((source_nest_kind list#kexpr)list)list#source_nest_state))` SUBST1_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN REWRITE_TAC[ALL2] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`h:(constant_val#num)list`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`source_whnfWalkFuel`;
     `[]:source_nest_hole list`;`source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`holes:kexpr list`;
     `block:source_block_shape`;`st:source_nest_state`;`FST(q:(source_nest_kind list#kexpr)list#source_nest_state)`;
     `SND(q:(source_nest_kind list#kexpr)list#source_nest_state)`]SOURCE_RAW_NONRECURSIVE_CTORS_CLOSED) THEN
    ASM_REWRITE_TAC[LENGTH;PAIR] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `c:constant_val#num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL[`h:(constant_val#num)list`;`c:constant_val#num`]) THEN ASM_REWRITE_TAC[MEM];
        FIRST_X_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[ASSUME `source_ctxNames ctx=source_memberNames block`;
          ASSUME `source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes)`])];SIMP_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`holes:kexpr list`;
     `block:source_block_shape`;`SND(q:(source_nest_kind list#kexpr)list#source_nest_state)`;
     `FST(qs:((source_nest_kind list#kexpr)list)list#source_nest_state)`;
     `SND(qs:((source_nest_kind list#kexpr)list)list#source_nest_state)`]) THEN
    ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`c:constant_val#num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`cs:(constant_val#num)list`;`c:constant_val#num`]) THEN ASM_REWRITE_TAC[MEM];SIMP_TAC[]]]);;
let source_nonrecursive_root_theorems=["SOURCE_RAW_NONRECURSIVE_ROOT_CLOSED",SOURCE_RAW_NONRECURSIVE_ROOT_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE ROOT VERIFIED] %s\n%!" name)source_nonrecursive_root_theorems;;
