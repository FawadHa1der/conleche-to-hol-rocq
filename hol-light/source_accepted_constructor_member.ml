(* A fitting accepted constructor is interpreted by the concrete primitive
   injection in the unchanged normalized-field least fixed point. *)
open Con_leche;;
open Source_recorded_constructor;;
let SOURCE_ACCEPTED_NONRECURSIVE_CONSTRUCTOR_MEMBER = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values m idx j fs xs.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   m<LENGTH(source_ctxNames ctx) /\
   st_mem S idx(source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)m) /\
   source_ctorFitsAt S cval(source_flattenEnv base)phi(iws phi)
    (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi))
    (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)
    (source_acceptedCarrier S cval(source_flattenEnv base)phi ctx rho values(iws phi)
      (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs))m idx j fs xs ==>
   st_mem S(source_injection S(Level_eval phi(source_ctxSort ctx))j xs)
    (st_app S(source_acceptedCarrier S cval(source_flattenEnv base)phi ctx rho values(iws phi)
      (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`phi:kname->num`;
    `ctx:source_nest_ctx`;`rho:num->V`;`values:V list`;`iws:(kname->num)->num->num`;`p1:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`idx:V`;`j:num`;`fs:kexpr list`;`xs:V list`]SOURCE_RECORDED_CONSTRUCTOR_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MP_TAC(SPECL[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;
      `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ACCEPTED_NONRECURSIVE_ROOT_RECORDS) THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES];
    MATCH_MP_TAC(SPEC_ALL SOURCE_ACCEPTED_RECORDED_FIELD_BOUND) THEN ASM_REWRITE_TAC[]]);;
let source_accepted_constructor_member_theorems=["SOURCE_ACCEPTED_NONRECURSIVE_CONSTRUCTOR_MEMBER",SOURCE_ACCEPTED_NONRECURSIVE_CONSTRUCTOR_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED CONSTRUCTOR MEMBER VERIFIED] %s\n%!" name)source_accepted_constructor_member_theorems;;
