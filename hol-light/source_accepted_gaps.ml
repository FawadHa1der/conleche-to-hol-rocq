(* Actual normalization in an accepted environment cannot introduce missing
   hole variables. Closing its output therefore gives a reading independent
   of those holes, without a semantic normalizer premise. *)
open Con_leche;;
open Source_accepted_structural;;
open Source_hole_closing;;
let SOURCE_GAPS_NO_OCCURRENCE = prove
 (`!e lo hi. (!i. lo<=i /\ i<hi ==> source_depthGap i e) ==>
   ~source_nestOcc [] lo hi e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_GAP;SOURCE_NEST_OCC;MEM;DE_MORGAN_THM] THEN MESON_TAC[]);;
let SOURCE_GAPS_READING_NO_HOLES = prove
 (`!e d lo hi. source_frame d e /\ (!i. lo<=i /\ i<hi ==> source_depthGap i e) ==>
   source_noHoles(source_closedHoles d lo hi)(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN
  EXISTS_TAC `[]:kname list` THEN ASM_MESON_TAC[SOURCE_GAPS_NO_OCCURRENCE;SOURCE_FRAME;SOURCE_WSCOPED_RANGE]);;
let SOURCE_ACCEPTED_WHNF_GAPS = prove
 (`!ds r pins out mode p d e w. source_checkFullFold r pins source_fullEmpty ds=INR out /\
   p<d /\ source_depthGap p e /\ source_frame d e /\
   source_call_whnf(source_core mode)(source_flattenEnv out)d e=INR w ==> source_depthGap p w`,
  MESON_TAC[SOURCE_ACCEPTED_FOLD_STRUCTURAL_CORE;SOURCE_CALLS_WHNF_GAP]);;
let SOURCE_FORMERS_WHNF_GAPS = prove
 (`!ds r pins base p isRec out cvs p1 mode i d e w.
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   i<d /\ source_depthGap i e /\ source_frame d e /\
   source_call_whnf(source_core mode)out d e=INR w ==> source_depthGap i w`,
  MESON_TAC[SOURCE_ACCEPTED_FORMERS_STRUCTURAL_CORE;SOURCE_CALLS_WHNF_GAP]);;
let SOURCE_FORMERS_WHNF_READING_NO_HOLES = prove
 (`!ds r pins base p isRec out cvs p1 mode d e w lo hi.
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   hi<=d /\ (!i. lo<=i /\ i<hi ==> source_depthGap i e) /\ source_frame d e /\
   source_call_whnf(source_core mode)out d e=INR w ==>
   source_noHoles(source_closedHoles d lo hi)(source_readAt d w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GAPS_READING_NO_HOLES THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`mode:source_mode`]
      SOURCE_ACCEPTED_FORMERS_STRUCTURAL_CORE) THEN ASM_REWRITE_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES] THEN ASM_MESON_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FORMERS_WHNF_GAPS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`mode:source_mode`;`d:num`;`e:kexpr`] THEN
    ASM_MESON_TAC[LTE_TRANS]]);;
let SOURCE_FORMERS_WHNF_READING_INDEPENDENT = prove
 (`!ds r pins base p isRec out cvs p1 mode d e w lo hi S cval phi rho rho'.
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   hi<=d /\ (!i. lo<=i /\ i<hi ==> source_depthGap i e) /\ source_frame d e /\
   source_call_whnf(source_core mode)out d e=INR w /\ source_agreeOff(source_closedHoles d lo hi)rho rho' ==>
   interp S cval out(source_readAt d w)phi rho=interp S cval out(source_readAt d w)phi rho'`,
  MESON_TAC[SOURCE_FORMERS_WHNF_READING_NO_HOLES;SOURCE_NO_HOLES_READING]);;
let source_accepted_gaps_theorems=[
 "SOURCE_GAPS_NO_OCCURRENCE",SOURCE_GAPS_NO_OCCURRENCE;
 "SOURCE_GAPS_READING_NO_HOLES",SOURCE_GAPS_READING_NO_HOLES;
 "SOURCE_ACCEPTED_WHNF_GAPS",SOURCE_ACCEPTED_WHNF_GAPS;
 "SOURCE_FORMERS_WHNF_GAPS",SOURCE_FORMERS_WHNF_GAPS;
 "SOURCE_FORMERS_WHNF_READING_NO_HOLES",SOURCE_FORMERS_WHNF_READING_NO_HOLES;
 "SOURCE_FORMERS_WHNF_READING_INDEPENDENT",SOURCE_FORMERS_WHNF_READING_INDEPENDENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED GAPS VERIFIED] %s\n%!" name)source_accepted_gaps_theorems;;
