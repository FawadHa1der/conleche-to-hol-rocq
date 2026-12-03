(* Preserve the actual graph-decoding witness when returning from the
   prepared constructor to the original typed major, including Prop. *)
open Con_leche;;
open Source_stored_prepared_major;;
open Source_class_graph;;
let SOURCE_LFP_PREPARED_DECODING = prove
 (`!S count data levels params member c D psi frame m j xs indices cval env phi rho d Gamma major prepared.
   SetTheory S /\ source_lfpInjectionLaw S D /\ m<source_lfpWidth D /\
   data c=D /\ levels c=psi /\ params c=frame /\ member c=m /\
   st_mem S(interp S cval env(source_readAt d major)phi rho)
    (st_app S(source_lfpCarrier S D psi frame m)(source_classPoint S data levels member c indices)) /\
   source_redClaim S cval env phi d major prepared /\ source_iotaGood S cval env phi d Gamma rho major /\
   GSat S cval env Gamma phi rho /\ GradedDenoted S cval env(source_readAt d major)phi rho /\
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)
      (interp S cval env(source_readAt d prepared)phi rho))(c,(j,xs)) ==>
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)
      (interp S cval env(source_readAt d major)phi rho))(c,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(source_classPoint S data levels member c indices)(source_lfpIndexSpace S D psi frame m) /\
    interp S cval env(source_readAt d prepared)phi rho=source_lfpInjection D psi m j xs` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_classDecoded S count data levels params member
      (c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)
        (interp S cval env(source_readAt d prepared)phi rho))(c,(j,xs))` THEN
    ASM_SIMP_TAC[SOURCE_CLASS_DECODED_TAG;SOURCE_CLASS_INDEX_SPACE] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d major)phi rho=source_lfpInjection D psi m j xs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_PREPARED_MAJOR_VALUE THEN
    MAP_EVERY EXISTS_TAC[`frame:num->V`;`source_classPoint S data levels member c indices`;
      `Gamma:kexpr list`;`prepared:kexpr`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d major)phi rho=interp S cval env(source_readAt d prepared)phi rho` SUBST1_TAC THENL
   [ASM_MESON_TAC[];FIRST_ASSUM ACCEPT_TAC]);;
let source_prepared_constructor_decoding_theorems=["SOURCE_LFP_PREPARED_DECODING",SOURCE_LFP_PREPARED_DECODING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREPARED CONSTRUCTOR DECODING VERIFIED] %s\n%!" name)source_prepared_constructor_decoding_theorems;;
