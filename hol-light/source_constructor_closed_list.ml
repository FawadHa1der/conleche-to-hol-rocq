(* The entire actual constructor loop returns closed readings for every
   nonrecursive member, retaining the input/output position correspondence. *)
open Con_leche;;
open Source_constructor_closed_record;;
let SOURCE_RAW_NONRECURSIVE_CTORS_CLOSED = prove
 (`!cs ctx r env fuel prog hi us ds holes block st outs st'.
   source_callsShift env r /\ source_callsFrames env r /\ ~source_blockRawRec block /\
   (!c. MEM c cs ==> (?ms. MEM ms(source_bs_members block) /\ MEM c(source_ms_ctors ms)) /\
     source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   source_boundVariables(APPEND ds holes) /\ LENGTH(source_memberNames block)=LENGTH holes /\
   hi=LENGTH(APPEND ds holes) /\ hi=source_hiAt ctx(LENGTH prog) /\ LENGTH ds=source_ctxNumParams ctx /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds(source_memberNames block)holes cs st=
     INR(outs,st') ==>
   ALL2(source_ctorRecordClosed hi(source_ctxNumParams ctx)hi)cs outs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds(source_memberNames block)holes [] st=INR(outs,st')` THEN
    REWRITE_TAC[SOURCE_NEST_CTORS;injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN ASM_MESON_TAC[ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `q:source_nest_kind list#kexpr`
    (X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list` SUBST1_TAC))(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THENL
   [STRIP_TAC THEN MP_TAC(SPECL[`CONS(h:constant_val#num)t`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
     `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
     `source_memberNames block`;`holes:kexpr list`;`st:source_nest_state`;`[]:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTORS_LENGTH) THEN
    ASM_REWRITE_TAC[LENGTH;NOT_SUC];ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[ALL2] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(?ms. MEM ms(source_bs_members block) /\ MEM(h:constant_val#num)(source_ms_ctors ms)) /\
     source_fvarRange(cv_type(FST h))=0 /\ source_bvarBound(cv_type(FST h))=0` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MEM];ALL_TAC] THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;
      `hi:num`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`block:source_block_shape`;`ms:source_member_shape`;
      `FST(h:constant_val#num)`;`SND(h:constant_val#num)`;`t:(constant_val#num)list`;`st:source_nest_state`;
      `FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`;
      `qs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_RAW_NONRECURSIVE_RECORD_CLOSED) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_MESON_TAC[];SIMP_TAC[]];
    SUBGOAL_THEN `?next. source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds(source_memberNames block)holes t next=INR(qs,st')`
      (X_CHOOSE_THEN `next:source_nest_state` ASSUME_TAC) THENL
     [MATCH_MP_TAC SOURCE_NEST_CTORS_TAIL_RUN THEN MAP_EVERY EXISTS_TAC[`h:constant_val#num`;`st:source_nest_state`;`q:source_nest_kind list#kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;
      `hi:num`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`block:source_block_shape`;`next:source_nest_state`;
      `qs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[MEM];SIMP_TAC[]]]);;
let source_constructor_closed_list_theorems=["SOURCE_RAW_NONRECURSIVE_CTORS_CLOSED",SOURCE_RAW_NONRECURSIVE_CTORS_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR CLOSED LIST VERIFIED] %s\n%!" name)source_constructor_closed_list_theorems;;
