(* Exact successful container transitions expose the fresh group frame,
   accepted-key gate, and original active stack without abstract callbacks. *)
open Con_leche;;
open Source_nest_frames;;
let SOURCE_NEST_CONT_NEW_RUN = prove
 (`!ctx r env rec prog kb n us ds np cty st out.
   source_nestContNew ctx r env rec prog kb n us ds np cty st=INR out <=>
   ?grp st1.
    source_nestGrowGroup ctx(source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds)))us ds
     (source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
    source_nestFrame ctx r env rec(source_nestWalkStack ctx prog ds)
     (source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds)))us ds np grp
     (SourceNestState(source_stateKeys st)
      (APPEND(MAP(\p. SourceNestKey(FST p)us ds)grp)(source_stateActive st))(source_stateCtorNfs st))=INR st1 /\
    out=(SourceNested(~(kb=0)),SourceNestState
     (if source_rootParams ctx ds then source_nestAcceptGroup us ds grp(source_stateKeys st1) else source_stateKeys st1)
     (source_stateActive st)(source_stateCtorNfs st1))`,
  REWRITE_TAC[SOURCE_NEST_CONT_NEW;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_NEST_CONT_KEY_RUN = prove
 (`!ctx r env rec prog kb n us ds np cty st out.
   source_nestContKey ctx r env rec prog kb n us ds np cty st=INR out <=>
   ~EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateActive st) /\
   ((source_rootParams ctx ds /\ EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys st) /\
      out=(SourceNested(~(kb=0)),st)) \/
    (~(source_rootParams ctx ds /\ EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys st)) /\
      source_nestContNew ctx r env rec prog kb n us ds np cty st=INR out))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateActive st)` THEN
  ASM_CASES_TAC `source_rootParams ctx ds` THEN
  ASM_CASES_TAC `EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys st)` THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CONT_KEY;SOURCE_FAIL;distinctness "sum";injectivity "sum";EQ_SYM_EQ]);;
let SOURCE_NEST_CONT_RUN = prove
 (`!ctx r env rec prog kb n us args st out.
   source_nestCont ctx r env rec prog kb n us args st=INR out <=>
   ?np cs ni ty. source_nestContainer ctx n=SOME(np,cs) /\ np<=LENGTH args /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(source_drop np args) /\
    ~(n=quotName) /\
    ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx(LENGTH prog))(source_take np args) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take np args))=INR(ni,ty) /\
    LENGTH args=np+ni /\
    source_nestContKey ctx r env rec prog kb n us(source_take np args)np ty st=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;NOT_LT] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN MAP_EVERY EXISTS_TAC[`FST(x:num#(constant_val#num)list)`;`SND(x:num#(constant_val#num)list)`;
      `FST(x'''':num#kexpr)`;`SND(x'''':num#kexpr)`] THEN ASM_REWRITE_TAC[PAIR];
    DISCH_THEN(X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `cs:(constant_val#num)list`
     (X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `(np:num,cs:(constant_val#num)list)` THEN ASM_REWRITE_TAC[FST;SND] THEN
    EXISTS_TAC `T` THEN ASM_REWRITE_TAC[LE_ADD] THEN EXISTS_TAC `T` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `T` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `(ni:num,ty:kexpr)` THEN ASM_REWRITE_TAC[FST;SND] THEN
    EXISTS_TAC `T` THEN ASM_REWRITE_TAC[]]);;
let source_nested_container_run_theorems=[
 "SOURCE_NEST_CONT_NEW_RUN",SOURCE_NEST_CONT_NEW_RUN;
 "SOURCE_NEST_CONT_KEY_RUN",SOURCE_NEST_CONT_KEY_RUN;
 "SOURCE_NEST_CONT_RUN",SOURCE_NEST_CONT_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED CONTAINER RUN VERIFIED] %s\n%!" name)source_nested_container_run_theorems;;
