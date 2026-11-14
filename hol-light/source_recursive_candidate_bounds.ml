(* Actual accepted sort checks bound every retained field at every candidate tuple in the current model. *)
open Con_leche;;
open Source_recursive_candidate_context;;
let SOURCE_RECURSIVE_CANDIDATE_FIELD_BOUNDS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values X.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\
   ~(Level_eval phi(source_ctxSort ctx)=0) /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))X ==>
   ALL2(ALL2(\c q. source_fieldBounds S
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi
     (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)
     (Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ABS_CTOR_ALL_BOUND THEN EXISTS_TAC `source_core mode` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;
      `st:source_nest_state`;`iws:(kname->num)->num->num`]SOURCE_ACTUAL_FORMERS_CORE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC(SPEC_ALL SOURCE_RECURSIVE_CANDIDATE_CONTEXT) THEN ASM_REWRITE_TAC[]]);;
let source_recursive_candidate_bounds_theorems=["SOURCE_RECURSIVE_CANDIDATE_FIELD_BOUNDS",SOURCE_RECURSIVE_CANDIDATE_FIELD_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE CANDIDATE BOUNDS VERIFIED] %s\n%!" name)source_recursive_candidate_bounds_theorems;;
