(* Instantiate the positivity-frame and hole-independence bridges with the
   actual checker following an arbitrary accepted fold and former stage. *)
open Con_leche;;
open Source_field_frames;;
open Source_gap_operations;;
open Source_positivity_frames;;
open Source_fueled_scopes;;
open Source_accepted_positivity;;
open Source_positivity_gaps;;
let SOURCE_FUELED_FORMERS_WHNF_FRAMES = prove
 (`!r base p isRec out cvs p1 mode knotFuel.
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) ==>
   source_whnfFrames(source_pureKnot mode knotFuel)out`,
  MESON_TAC[SOURCE_FUELED_FORMERS_STRUCTURAL;SOURCE_STRUCTURAL_WHNF_FRAMES]);;
let SOURCE_FUELED_FORMERS_POS_FRAME = prove
 (`!r base p isRec out cvs p1 mode knotFuel fuel ctx prog dep kb e st q.
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_frame dep e /\
   source_nestPos(source_pureKnot mode knotFuel)out ctx fuel prog dep kb e st=INR q ==>
   source_frame dep(FST(SND q))`,
  MESON_TAC[SOURCE_FUELED_FORMERS_WHNF_FRAMES;SOURCE_NEST_POS_FRAME]);;
let SOURCE_FUELED_FORMERS_POS_NO_HOLES = prove
 (`!r base p isRec out cvs p1 mode knotFuel fuel ctx prog dep kb e st q lo hi.
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_frame dep e /\
   hi<=dep /\ (!i. lo<=i /\ i<hi ==> source_depthGap i e) /\
   source_nestPos(source_pureKnot mode knotFuel)out ctx fuel prog dep kb e st=INR q ==>
   source_noHoles(source_closedHoles dep lo hi)(source_readAt dep(FST(SND q)))`,
  MESON_TAC[SOURCE_FUELED_FORMERS_STRUCTURAL;SOURCE_STRUCTURAL_POS_READING_NO_HOLES]);;
let SOURCE_FUELED_FORMERS_ORDINARY_FIELDS = prove
 (`!r base p isRec out cvs p1 mode knotFuel n ctx fuel prog dep j cur st ks nds body st'.
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_frame(dep+j)cur /\
   source_nestFields(source_nestPos(source_pureKnot mode knotFuel)out ctx fuel)prog dep n j cur st=INR(ks,(nds,(body,st'))) /\
   ALL source_kindOrdinary ks /\ source_hiAt ctx(LENGTH prog)<=dep+j ==>
   source_teleNoHoles(source_closedHoles(dep+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))
    (source_readFields(dep+j)nds)`,
  MESON_TAC[SOURCE_FUELED_FORMERS_WHNF_FRAMES;SOURCE_CHECKED_ORDINARY_FIELDS_CLOSED]);;
let source_fueled_positivity_theorems=[
 "SOURCE_FUELED_FORMERS_WHNF_FRAMES",SOURCE_FUELED_FORMERS_WHNF_FRAMES;
 "SOURCE_FUELED_FORMERS_POS_FRAME",SOURCE_FUELED_FORMERS_POS_FRAME;
 "SOURCE_FUELED_FORMERS_POS_NO_HOLES",SOURCE_FUELED_FORMERS_POS_NO_HOLES;
 "SOURCE_FUELED_FORMERS_ORDINARY_FIELDS",SOURCE_FUELED_FORMERS_ORDINARY_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FUELED POSITIVITY VERIFIED] %s\n%!" name)source_fueled_positivity_theorems;;
