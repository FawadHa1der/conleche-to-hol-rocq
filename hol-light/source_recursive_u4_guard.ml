(* Retain the actual U4 guard from successful constructor normalization.
   No synthetic dependency check is substituted for the executed guard. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_fields;;
open Source_ctor_entry_records;;
open Source_constructor_run_rows;;
let SOURCE_NEST_CTOR_U4_GUARD = prove
 (`!ctx r env rec prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR(CONS(ks,closed)outs,st') ==>
   !j. j<nf /\ ~source_kindOrdinary(source_getDefault ks j SourceOrdinary) ==>
     ~source_structUsedLater closed 0 j`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    LET_DEF;LET_END_DEF;FST;SND;injectivity "sum";PAIR_EQ;injectivity "list";GSYM EX_MEM;SOURCE_SEQ_MEMBER] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_CTORS_U4_GUARD = prove
 (`!cs ctx r env rec prog hi us ds names holes st outs st'.
   source_nestCtors ctx r env rec prog hi us ds names holes cs st=INR(outs,st') ==>
   ALL2(\c q. !j. j<SND c /\ ~source_kindOrdinary(source_getDefault(FST q)j SourceOrdinary) ==>
     ~source_structUsedLater(SND q)0 j)cs outs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. ?rest s qs s'.
    source_nestCtors ctx r env rec prog hi us ds names holes(CONS c rest)s=INR(CONS q qs,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN
    DISCH_THEN(X_CHOOSE_THEN `rest:(constant_val#num)list`(X_CHOOSE_THEN `s:source_nest_state`
      (X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC)))) THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
      `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
      `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
      `FST(c:constant_val#num)`;`SND(c:constant_val#num)`;`rest:(constant_val#num)list`;`s:source_nest_state`;
      `FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`;`qs:(source_nest_kind list#kexpr)list`;`s':source_nest_state`]
      SOURCE_NEST_CTOR_U4_GUARD) THEN ASM_REWRITE_TAC[PAIR];
    MATCH_MP_TAC SOURCE_NEST_CTORS_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[]]);;
let source_recursive_u4_guard_theorems = [
 "SOURCE_NEST_CTOR_U4_GUARD",SOURCE_NEST_CTOR_U4_GUARD;
 "SOURCE_NEST_CTORS_U4_GUARD",SOURCE_NEST_CTORS_U4_GUARD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE U4 GUARD VERIFIED] %s\n%!" name)source_recursive_u4_guard_theorems;;
