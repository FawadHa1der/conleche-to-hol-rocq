(* Preserve the actual validation calls through both constructor list loops.
   These are source guard results, not an assumed declaration certificate. *)
open Con_leche;;
open Source_resolution_accepted_domains;;
let SOURCE_SUM_CTOR_VALIDATED = prove
 (`!r env0 env t lps np ni s prop large cv nf cvTa q.
   source_checkSumCtor r env0 env t lps np ni s prop large cv nf cvTa=INR q ==>
   source_checkConstantVal r env(FST q)=INR T`,
  REWRITE_TAC[SOURCE_CHECK_SUM_CTOR;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST] THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT]);;
let SOURCE_SUM_CTORS_VALIDATED = prove
 (`!cs r env0 env t lps np ni s prop large cvTa qs.
   source_checkSumCtors r env0 env t lps np ni s prop large cvTa cs=INR qs ==>
   ALL(\c. source_checkConstantVal r env(FST c)=INR T)(FST qs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST;ALL] THEN
  ASM_MESON_TAC[SOURCE_SUM_CTOR_VALIDATED]);;
let SOURCE_BLOCK_CTORS_VALIDATED = prove
 (`!members r env0 env p q. source_checkBlockCtors r env0 env p members=INR q ==>
   ALL(ALL(\c. source_checkConstantVal r env(FST c)=INR T))(FST q)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST;ALL] THEN CONJ_TAC THENL
   [(fun ((asl,w)as goal)->
     let parts th=let l,z=dest_eq(concl th) in let f,ra=strip_comb l in
      if fst(dest_const f)="source_checkSumCtors" then ra,rand z else failwith "ctor run" in
     let ra,qs=parts(List.find(fun th->can parts th)(List.map snd asl)) in
     MATCH_MP_TAC(SPECL([List.nth ra 11]@List.init 11(List.nth ra)@[qs])SOURCE_SUM_CTORS_VALIDATED)goal) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let source_resolution_ctor_checks_theorems=[
 "SOURCE_SUM_CTOR_VALIDATED",SOURCE_SUM_CTOR_VALIDATED;
 "SOURCE_SUM_CTORS_VALIDATED",SOURCE_SUM_CTORS_VALIDATED;
 "SOURCE_BLOCK_CTORS_VALIDATED",SOURCE_BLOCK_CTORS_VALIDATED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION CTOR CHECKS VERIFIED] %s\n%!" name)source_resolution_ctor_checks_theorems;;
