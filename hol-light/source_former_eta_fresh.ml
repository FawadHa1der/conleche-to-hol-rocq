(* Fresh constructor guards make new eta-capable formers inert before their
   constructors are installed. These are properties of the source checks. *)
open Con_leche;;
open Source_constructor_indices;;
let SOURCE_SUM_CTOR_FRESH = prove
 (`!r env0 env t lps np ni s prop large cv nf cvTa q.
   source_checkSumCtor r env0 env t lps np ni s prop large cv nf cvTa=INR q ==>
   Env_find env(cv_name cv)=NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_CTOR] THEN ONCE_REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:bool`(CONJUNCTS_THEN2 ASSUME_TAC(K ALL_TAC))) THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_SUM_CTORS_FRESH = prove
 (`!cs r env0 env t lps np ni s prop large cvTa qs.
   source_checkSumCtors r env0 env t lps np ni s prop large cvTa cs=INR qs ==>
   ALL(\c. Env_find env(cv_name(FST c))=NONE)(FST qs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST;ALL] THEN
  ASM_MESON_TAC[SOURCE_SUM_CTOR_FRESH;SOURCE_SUM_CTOR_PRESERVES]);;
let SOURCE_BLOCK_CTORS_FRESH = prove
 (`!members r env0 env p q. source_checkBlockCtors r env0 env p members=INR q ==>
   ALL(ALL(\c. Env_find env(cv_name(FST c))=NONE))(FST q)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[FST;ALL] THEN CONJ_TAC THENL
   [(fun ((asl,w)as goal)->
     let parts th=let l,z=dest_eq(concl th) in let f,ra=strip_comb l in
      if fst(dest_const f)="source_checkSumCtors" then ra,rand z else failwith "constructor run" in
     let ra,qs=parts(List.find(fun th->can parts th)(List.map snd asl)) in
     MATCH_MP_TAC(SPECL([List.nth ra 11]@List.init 11(List.nth ra)@[qs])SOURCE_SUM_CTORS_FRESH)goal) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_BLOCK_CAPS_ETA_CTOR = prove
 (`!p m isRec. caps_eta(source_blockCapsAt p m isRec) ==>
   ?c. source_ms_ctors(source_blockMemberAt p m)=[c] /\
    caps_etaCtor(source_blockCapsAt p m isRec)=cv_name(FST c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_CAPS;LET_DEF;LET_END_DEF] THEN
  DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `c:constant_val#num`
    (X_CHOOSE_THEN `cs:(constant_val#num)list` SUBST1_TAC))
    (ISPEC `source_ms_ctors(source_blockMemberAt p m)`(cases "list")) THENL
   [REWRITE_TAC[caps_eta];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `cs:(constant_val#num)list`(cases "list")) THEN
  REWRITE_TAC[caps_eta;caps_etaCtor] THEN DISCH_TAC THEN EXISTS_TAC `c:constant_val#num` THEN REWRITE_TAC[]);;
let SOURCE_CHECKED_ETA_CTOR_ABSENT = prove
 (`!r env0 env p cvs q m isRec.
   LENGTH(source_bs_members p)=LENGTH cvs /\
   source_checkBlockCtors r env0 env p(source_zip(source_bs_members p)cvs)=INR q /\
   m<LENGTH(source_memberNames p) /\ caps_eta(source_blockCapsAt p m isRec) ==>
   Env_find env(caps_etaCtor(source_blockCapsAt p m isRec))=NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(q:((constant_val#num)list)list#((klevel list)list)list)=MAP source_ms_ctors(source_bs_members p)` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`r:source_calls`;`env0:kenv`;`env:kenv`;`p:source_block_shape`;`cvs:constant_val list`;
     `q:((constant_val#num)list)list#((klevel list)list)list`]SOURCE_CHECKED_CTOR_ROWS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\c. Env_find env(cv_name(FST c))=NONE))(MAP source_ms_ctors(source_bs_members p))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p)(cvs:constant_val list)`;`r:source_calls`;`env0:kenv`;`env:kenv`;
      `p:source_block_shape`;`q:((constant_val#num)list)list#((klevel list)list)list`]SOURCE_BLOCK_CTORS_FRESH) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_blockMemberAt p m)(source_bs_members p)` ASSUME_TAC THENL
   [UNDISCH_TAC `m<LENGTH(source_memberNames p)` THEN REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT;MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`m:num`;`isRec:bool`]SOURCE_BLOCK_CAPS_ETA_CTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ALL(ALL(\c. Env_find env(cv_name(FST c))=NONE))(MAP source_ms_ctors(source_bs_members p))` THEN
  REWRITE_TAC[ALL_MAP;GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `source_blockMemberAt p m`) THEN ASM_REWRITE_TAC[o_THM;ALL;MEM;FST]);;
let source_former_eta_fresh_theorems=[
 "SOURCE_SUM_CTOR_FRESH",SOURCE_SUM_CTOR_FRESH;
 "SOURCE_SUM_CTORS_FRESH",SOURCE_SUM_CTORS_FRESH;
 "SOURCE_BLOCK_CTORS_FRESH",SOURCE_BLOCK_CTORS_FRESH;
 "SOURCE_BLOCK_CAPS_ETA_CTOR",SOURCE_BLOCK_CAPS_ETA_CTOR;
 "SOURCE_CHECKED_ETA_CTOR_ABSENT",SOURCE_CHECKED_ETA_CTOR_ABSENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER ETA FRESH VERIFIED] %s\n%!" name)source_former_eta_fresh_theorems;;
