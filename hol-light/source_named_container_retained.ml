(* Exact selected constructor metadata suffices for lookup retention;
   coverage of unrelated native formers is unnecessary. *)
open Con_leche;;
open Source_container_retained;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_data;;
open Source_block_telescope;;
let SOURCE_NAMED_CONTAINER_METADATA = prove
 (`!S D env m ind former caps.
   source_lfpFormerEntry D env m ind former caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D ==>
   !n. MEM n(caps_ctors caps) ==> ?ci. Env_find env n=SOME ci`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `caps_ctors caps=source_lfpCtorNames D m` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `?j. source_nthOption(source_lfpCtorNames D m)j=SOME n`
    (X_CHOOSE_TAC `j:num`) THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`n:kname`]
    SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_NAMED_CONTAINER_PRESENT_GROWTH = prove
 (`!S D env next m ind former caps.
   source_lfpFormerEntry D env m ind former caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\ source_lookupGrowth env next ==>
   source_targetCtorsOf next ind=source_targetCtorsOf env ind`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TARGET_CONTAINER_LOOKUP_GROWTH THEN
  MAP_EVERY EXISTS_TAC[`former:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];
    MATCH_MP_TAC SOURCE_NAMED_CONTAINER_METADATA THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`ind:kname`;`former:constant_val`] THEN
    ASM_REWRITE_TAC[]]);;
let source_named_container_retained_theorems=[
 "SOURCE_NAMED_CONTAINER_METADATA",SOURCE_NAMED_CONTAINER_METADATA;
 "SOURCE_NAMED_CONTAINER_PRESENT_GROWTH",SOURCE_NAMED_CONTAINER_PRESENT_GROWTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED CONTAINER RETAINED VERIFIED] %s\n%!" name)source_named_container_retained_theorems;;
