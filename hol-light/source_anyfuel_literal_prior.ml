(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_fueled_literal_support;;
open Source_fueled_resolution;;
open Source_literal_formers;;
open Source_literal_prior;;

let SOURCE_ANYFUEL_CHECKED_FORMER_LITERAL_PRIOR = prove
 (`!mode anyFuel r env p isRec out cvs p1 cv. source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T ==> source_literalsResolved env(cv_type cv)`,
  MESON_TAC[SOURCE_FUELED_FORMER_LITERAL_PRIOR;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;

let SOURCE_ANYFUEL_ACCEPTED_CTOR_LITERALS_PRIOR = prove
 (`!mode anyFuel r env p isRec out cvs p1 env0 members css sorts. source_storedResolved env env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)env0 out p1 members=INR(css,sorts) ==>
   !cs c. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved env)(FST(source_piBinders(cv_type(FST c))))`,
  MESON_TAC[SOURCE_FUELED_CTOR_LITERALS_PRIOR;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_literal_prior_theorems=[
 "SOURCE_ANYFUEL_CHECKED_FORMER_LITERAL_PRIOR",SOURCE_ANYFUEL_CHECKED_FORMER_LITERAL_PRIOR;
 "SOURCE_ANYFUEL_ACCEPTED_CTOR_LITERALS_PRIOR",SOURCE_ANYFUEL_ACCEPTED_CTOR_LITERALS_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_literal_prior_theorems;;
