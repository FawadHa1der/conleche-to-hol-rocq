(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_prefix;;
open Source_constructor_indices;;
open Source_fueled_resolution;;
open Source_fueled_root_records;;

let SOURCE_ANYFUEL_ACCEPTED_FORMER_BINDINGS = prove
 (`!ds r pins base p isRec out cvs p1 ctx hs.
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_boundVariables(APPEND(source_ctxParams ctx)hs)`,
  MESON_TAC[SOURCE_FUELED_FORMER_BINDINGS;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;

let SOURCE_ANYFUEL_ACCEPTED_NONRECURSIVE_ROOT_RECORDS = prove
 (`!ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode anyFuel outs st.
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(source_ctorRecordClosed(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(source_ctxNumParams ctx)
     (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))))(MAP source_ms_ctors(source_bs_members p1))outs`,
  MESON_TAC[SOURCE_FUELED_NONRECURSIVE_ROOT_RECORDS;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_accepted_root_records_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_FORMER_BINDINGS",SOURCE_ANYFUEL_ACCEPTED_FORMER_BINDINGS;
 "SOURCE_ANYFUEL_ACCEPTED_NONRECURSIVE_ROOT_RECORDS",SOURCE_ANYFUEL_ACCEPTED_NONRECURSIVE_ROOT_RECORDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_accepted_root_records_theorems;;
