(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_fueled_resolution;;
open Source_fueled_root_resolution;;
open Source_resolution_ctor_rows;;
open Source_resolution_root;;

let SOURCE_ANYFUEL_ACCEPTED_NONREC_ROOT_RESOLVES = prove
 (`!S cval env r p isRec out cvs p1 ctx hs cr css sorts mode anyFuel outs st.
   source_envScoped env /\ source_storedResolved env env /\ source_resolutionProjections env env /\ source_resolutionInstalledHeads env env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   ~source_blockRawRec p1 /\ source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   (!cs c. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved env)(FST(source_piBinders(cv_type(FST c))))) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  MESON_TAC[SOURCE_FUELED_NONREC_ROOT_RESOLVES;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_resolution_root_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_NONREC_ROOT_RESOLVES",SOURCE_ANYFUEL_ACCEPTED_NONREC_ROOT_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_resolution_root_theorems;;
