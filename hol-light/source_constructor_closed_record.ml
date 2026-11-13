(* A closed semantic reading is attached to each actual source output record,
   using its declared field count rather than an assumed telescope. *)
open Con_leche;;
open Source_constructor_reading_parts;;
let SOURCE_CTOR_RECORD_CLOSED = new_definition
 `source_ctorRecordClosed d lo hi (c:constant_val#num)(q:source_nest_kind list#kexpr) <=>
   source_teleNoHoles(source_closedHoles d lo hi)(source_readCtorFields d(SND c)(SND q)) /\
   ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)(source_readCtorFields d(SND c)(SND q))))
    (source_readCtorResults d(SND c)(SND q))`;;
let SOURCE_RAW_NONRECURSIVE_RECORD_CLOSED = prove
 (`!ctx r env fuel prog hi us ds holes block ms cv nf cs st ks closed outs st'.
   source_callsShift env r /\ source_callsFrames env r /\
   ~source_blockRawRec block /\ MEM ms(source_bs_members block) /\ MEM(cv,nf)(source_ms_ctors ms) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_boundVariables(APPEND ds holes) /\ LENGTH(source_memberNames block)=LENGTH holes /\
   hi=LENGTH(APPEND ds holes) /\ hi=source_hiAt ctx(LENGTH prog) /\ LENGTH ds=source_ctxNumParams ctx /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds(source_memberNames block)holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   source_ctorRecordClosed hi(source_ctxNumParams ctx)hi(cv,nf)(ks,closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;
    `hi:num`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`block:source_block_shape`;`ms:source_member_shape`;`cv:constant_val`;`nf:num`;
    `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_RAW_NONRECURSIVE_CTOR_OUTPUT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN DISCH_THEN(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[SOURCE_CTOR_RECORD_CLOSED;SND] THEN MATCH_MP_TAC SOURCE_READ_CTOR_NO_HOLES THEN
  MAP_EVERY EXISTS_TAC[`nds:kexpr list`;`body:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_CTORS_TAIL_RUN = prove
 (`!ctx r env rec prog hi us ds names holes c cs st q outs st'.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS c cs)st=INR(CONS q outs,st') ==>
   ?next. source_nestCtors ctx r env rec prog hi us ds names holes cs next=INR(outs,st')`,
  REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ;injectivity "list"] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[PAIR]);;
let source_constructor_closed_record_theorems=[
 "SOURCE_RAW_NONRECURSIVE_RECORD_CLOSED",SOURCE_RAW_NONRECURSIVE_RECORD_CLOSED;
 "SOURCE_NEST_CTORS_TAIL_RUN",SOURCE_NEST_CTORS_TAIL_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR CLOSED RECORD VERIFIED] %s\n%!" name)source_constructor_closed_record_theorems;;
