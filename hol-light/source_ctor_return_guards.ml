(* Retain both exact return-shape guards and the field/index resolution
   guards from the successful source constructor checks. *)
open Con_leche;;
open Source_block_constructors;;
let SOURCE_CTOR_RETURN_CHECKED = new_definition
 `source_ctorReturnChecked support t lps np ni(cv:constant_val)nf <=>
   ?raw pvars after xvars body.
    source_stripPis(np+nf)(cv_type cv)=SOME raw /\
    source_structCtorResidOk t lps np nf ni(SND raw) /\
    source_openPisAtFvars np(cv_type cv)0=SOME(pvars,after) /\
    source_openPisAtFvars nf after np=SOME(xvars,body) /\
    getAppFn body=EConst t(MAP LParam lps) /\
    source_take np(getAppArgs body)=pvars /\ LENGTH(getAppArgs body)=np+ni /\
    ALL(\x. source_constsResolve support(source_fvarTypeD x))xvars /\
    ALL(source_constsResolve support)(source_drop np(getAppArgs body))`;;
let SOURCE_SUM_CTOR_RETURN_CHECKED = prove
 (`!r support env t lps np ni s prop large cv nf cvTa q.
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR q ==>
   source_ctorReturnChecked support t lps np ni cv nf`,
  REWRITE_TAC[SOURCE_CHECK_SUM_CTOR;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    injectivity "sum"] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED] THEN
  MAP_EVERY EXISTS_TAC[`x':kexpr list#kexpr`;`FST(x''' :kexpr list#kexpr)`;`SND(x''' :kexpr list#kexpr)`;
    `FST(x'''''' :kexpr list#kexpr)`;`SND(x'''''' :kexpr list#kexpr)`] THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[]);;
let SOURCE_SUM_CTORS_RETURN_CHECKED = prove
 (`!cs r support env t lps np ni s prop large cvTa qs.
   source_checkSumCtors r support env t lps np ni s prop large cvTa cs=INR qs ==>
   ALL(\c. source_ctorReturnChecked support t lps np ni(FST c)(SND c))cs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_SUM_CTOR_RETURN_CHECKED];ASM_MESON_TAC[]]);;
let SOURCE_BLOCK_CTORS_RETURN_CHECKED = prove
 (`!members r support env p q.
   source_checkBlockCtors r support env p members=INR q ==>
   ALL(\m. ALL(\c. source_ctorReturnChecked support(cv_name(source_ms_cvT(FST m)))(source_blockLps p)
     (source_bs_nP p)(source_ms_nIdx(FST m))(FST c)(SND c))(source_ms_ctors(FST m)))members`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THENL
   [(fun ((asl,w)as goal)->
     let parts th=let l,z=dest_eq(concl th) in let f,ra=strip_comb l in
      if fst(dest_const f)="source_checkSumCtors" then ra,rand z else failwith "ctor run" in
     let ra,qs=parts(List.find(fun th->can parts th)(List.map snd asl)) in
     MATCH_MP_TAC(SPECL([List.nth ra 11]@List.init 11(List.nth ra)@[qs])SOURCE_SUM_CTORS_RETURN_CHECKED)goal) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let source_ctor_return_guards_theorems=[
 "SOURCE_SUM_CTOR_RETURN_CHECKED",SOURCE_SUM_CTOR_RETURN_CHECKED;
 "SOURCE_SUM_CTORS_RETURN_CHECKED",SOURCE_SUM_CTORS_RETURN_CHECKED;
 "SOURCE_BLOCK_CTORS_RETURN_CHECKED",SOURCE_BLOCK_CTORS_RETURN_CHECKED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR RETURN GUARDS VERIFIED] %s\n%!" name)source_ctor_return_guards_theorems;;
