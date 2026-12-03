(* Arbitrary-fuel root normalization preserves references to actual prior
   constants; the existing generic resolution knot supplies the induction. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_resolution_context;;
open Source_resolution_root;;
open Source_resolution_ctor_rows;;
open Source_resolution_formers;;
let SOURCE_FUELED_NONREC_ROOT_RESOLVES = prove
 (`!S cval env r p isRec out cvs p1 ctx hs cr css sorts mode fuel outs st.
   source_envScoped env /\ source_storedResolved env env /\ source_resolutionProjections env env /\ source_resolutionInstalledHeads env env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   ~source_blockRawRec p1 /\ source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   (!cs c. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved env)(FST(source_piBinders(cv_type(FST c))))) /\
   source_nestRoot(source_pureKnot mode fuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NONREC_ROOT_FIELDS_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`out:kenv`;`hs:kexpr list`;`source_emptyNestState`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT];
    SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ASM_MESON_TAC[SOURCE_CHECKED_NONREC_ROWS_RESOLVED]];
    ASM_MESON_TAC[SOURCE_ACCEPTED_BLOCK_CONTEXT_RESOLVES];
    ASM_MESON_TAC[SOURCE_SCOPED_FORMER_BINDINGS]]);;
let source_fueled_root_resolution_theorems=["SOURCE_FUELED_NONREC_ROOT_RESOLVES",SOURCE_FUELED_NONREC_ROOT_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED ROOT RESOLUTION VERIFIED] %s\n%!" name)source_fueled_root_resolution_theorems;;
