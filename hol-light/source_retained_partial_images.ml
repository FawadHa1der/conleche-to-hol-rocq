(* Concrete restored source images retain their exact equations through
   constructor installation; unchanged variable slots need no name premise. *)
open Con_leche;;
open Source_partial_reading;;
open Source_resolution_reading;;
open Source_resolution_fields;;
open Source_nest_images_resolution;;
let SOURCE_RETAINED_PARTIAL_IMAGES = prove
 (`!S cval env next out phi f ds dt rho target.
   source_retainedNames cval env next out /\
   (!i h. i<ds /\ f i=SOME h ==> source_constsResolve env h) ==>
   (source_partialImages S next out phi f ds dt rho target <=>
    source_partialImages S cval env phi f ds dt rho target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PARTIAL_IMAGES] THEN
  MATCH_MP_TAC(MESON[] `(!i:num. P i <=> Q i) ==> ((!i:num. P i) <=> (!i:num. Q i))`) THEN
  X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i<ds` THEN ASM_REWRITE_TAC[] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
   (ISPEC `(f:num->kexpr option)i`(cases "option")) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `interp S next out(source_readAt dt h)phi target=interp S cval env(source_readAt dt h)phi target`
   (fun th->REWRITE_TAC[th]) THEN MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC SOURCE_RESOLVE_READ_AT] THEN
  MP_TAC(SPECL[`i:num`;`h:kexpr`](ASSUME `!i h. i<ds /\ f i=SOME h ==> source_constsResolve env h`)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_RETAINED_NEST_PARTIAL_IMAGES = prove
 (`!S cval env next out phi ctx prog dt rho target.
   source_retainedNames cval env next out /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))prog ==>
   (source_partialImages S next out phi(source_nestHoleImg ctx prog)(source_hiAt ctx(LENGTH prog))dt rho target <=>
    source_partialImages S cval env phi(source_nestHoleImg ctx prog)(source_hiAt ctx(LENGTH prog))dt rho target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RETAINED_PARTIAL_IMAGES THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`prog:source_nest_hole list`;`ctx:source_nest_ctx`;`env:kenv`]SOURCE_NEST_HOLE_IMAGES_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]]);;
let source_retained_partial_images_theorems=[
 "SOURCE_RETAINED_PARTIAL_IMAGES",SOURCE_RETAINED_PARTIAL_IMAGES;
 "SOURCE_RETAINED_NEST_PARTIAL_IMAGES",SOURCE_RETAINED_NEST_PARTIAL_IMAGES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED PARTIAL IMAGES VERIFIED] %s\n%!" name)source_retained_partial_images_theorems;;
