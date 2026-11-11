(* Accepted generated recursors preserve the actual stored nested-pin and
   prefix bounds consumed by the concrete structural knot. *)
open Con_leche;;
open Source_stored_rec_scope;;
open Source_value_install;;
let SOURCE_RULES_SCOPE_EMPTY = prove
 (`source_rulesScoped Env_empty`,
  REWRITE_TAC[SOURCE_RULES_SCOPED;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_RULES_SCOPE_CONS = prove
 (`!env ci. source_rulesScoped env /\
   (!cv mI rP rules. ci=CIRec cv mI rP rules ==>
    rP<=mI+1 /\ (!rl ls pins. MEM rl rules /\ rr_fire rl=FireNested ls pins ==> source_pinsScoped rP pins)) ==>
   source_rulesScoped(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_RULES_SCOPED] THEN MESON_TAC[SOURCE_LOOKUP_FRESH_ENTRY]);;
let SOURCE_CONS_BLOCK_RECS_RULES_SCOPE = prove
 (`!out find p i env. source_rulesScoped env /\
   (!j q. source_nthOption out j=SOME q ==>
    source_rulePrefixAt p(i+j)<=source_majorIdxAt p(i+j)+1 /\
    (!rl ls pins. MEM rl(source_tgtStoredRules find(FST q)(source_rulePrefixAt p(i+j))(FST(SND q))(SND(SND q))) /\
     rr_fire rl=FireNested ls pins ==> source_pinsScoped(source_rulePrefixAt p(i+j))pins)) ==>
   source_rulesScoped(source_consBlockRecsT find p i out env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RULES_SCOPE_CONS THEN ASM_REWRITE_TAC[injectivity "constant_info"] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`h:constant_val#source_target_major#kexpr list`]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`j:num`;`q:constant_val#source_target_major#kexpr list`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC j`;`q:constant_val#source_target_major#kexpr list`]) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES]]);;
let SOURCE_ACCEPTED_RECS_RULES_SCOPE = prove
 (`!r env envR p g incoming classes gens out recOf find base.
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens classes=INR out /\
   ALL(source_majorParamScope(source_genNumParams g))(source_genClasses g) /\ source_rulesScoped base ==>
   source_rulesScoped(source_consBlockRecsT find p 0 out base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CONS_BLOCK_RECS_RULES_SCOPE THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_REC_BOUNDS];ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_PINS]]);;
let SOURCE_GEN_REC_RULES_SCOPE = prove
 (`!r env p nested params tbl rd ms cvs block out find base.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out /\
   ALL(source_majorParamScope(source_bs_nP p))ms /\ source_rulesScoped base ==>
   source_rulesScoped(source_consBlockRecsT find p 0 out base)`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args name th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)=name then xs else failwith "generated call" in
   let get name=let th=List.find(fun th->can(args name)th)(List.map snd asl) in args name th in
   let ra=get "source_classRecsRulesOk" and ta=get "source_classRecTysOk" in
   MATCH_MP_TAC(SPECL[List.nth ra 0;List.nth ra 1;List.nth ra 2;`p:source_block_shape`;List.nth ra 3;
    List.nth ta 5;List.nth ra 6;List.nth ra 5;`out:(constant_val#source_target_major#kexpr list)list`;
    List.nth ra 4;`find:kname->constant_info option`;`base:kenv`]SOURCE_ACCEPTED_RECS_RULES_SCOPE)goal) THEN
  ASM_REWRITE_TAC[SOURCE_GEN_WITH_PREFIX_FIELDS;SOURCE_GENNUMPARAMS;SOURCE_GENCLASSES] THEN
  ASM_MESON_TAC[SOURCE_CLASSES_NFS_SCOPE]);;
let source_rule_scope_install_theorems=[
 "SOURCE_RULES_SCOPE_EMPTY",SOURCE_RULES_SCOPE_EMPTY;
 "SOURCE_RULES_SCOPE_CONS",SOURCE_RULES_SCOPE_CONS;
 "SOURCE_CONS_BLOCK_RECS_RULES_SCOPE",SOURCE_CONS_BLOCK_RECS_RULES_SCOPE;
 "SOURCE_ACCEPTED_RECS_RULES_SCOPE",SOURCE_ACCEPTED_RECS_RULES_SCOPE;
 "SOURCE_GEN_REC_RULES_SCOPE",SOURCE_GEN_REC_RULES_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RULE SCOPE INSTALL VERIFIED] %s\n%!" name)source_rule_scope_install_theorems;;
