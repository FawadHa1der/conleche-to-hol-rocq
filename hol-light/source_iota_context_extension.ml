(* The actual semantic annotation context extends across arbitrary typed
   member-hole prefixes; source variable annotations need not be rebuilt. *)
open Con_leche;;
open Source_iota_fit;;
open Source_binder;;
open Source_hole_spines;;
open Source_binding_context;;
open Source_nat_wf_context;;
let SOURCE_IOTA_GOOD_WEAKEN = prove
 (`!S cval env phi d Gamma rho e A x. source_iotaGood S cval env phi d Gamma rho e ==>
   source_iotaGood S cval env phi(SUC d)(CONS A Gamma)(vpush x rho)e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_WEAKEN];
    ASM_MESON_TAC[SOURCE_CTX_WEAKEN;SOURCE_FRAME];
    MATCH_MP_TAC SOURCE_LEAVES_GR_WEAKEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[SOURCE_FRAME]]);;
let SOURCE_IOTA_GOOD_PREFIX = prove
 (`!tys xs S cval env phi d Gamma rho e. LENGTH xs=LENGTH tys /\
   source_iotaGood S cval env phi d Gamma rho e ==>
   source_iotaGood S cval env phi(d+LENGTH tys)(APPEND(REVERSE tys)Gamma)(source_consValues xs rho)e`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
    REWRITE_TAC[LENGTH;NOT_SUC;REVERSE;APPEND;SOURCE_CONS_VALUES;ADD_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;REVERSE;GSYM APPEND_ASSOC;APPEND;SOURCE_CONS_VALUES;ADD_CLAUSES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`a1:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`SUC d`;`CONS(h:kexpr)Gamma`;`vpush(a0:V)rho`;`e:kexpr`]) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_IOTA_GOOD_WEAKEN THEN ASM_REWRITE_TAC[]);;
let SOURCE_IOTA_GOOD_ANNOTATED_LOOKUP = prove
 (`!S cval env phi d Gamma rho i A. i<d /\ source_frame i A /\
   source_iotaGood S cval env phi d Gamma rho A /\
   ctx_lookup Gamma(d-1-i)=SOME(source_readAt i A) /\
   source_gradedTy S cval env phi rho(source_readAt d A) ==>
   source_iotaGood S cval env phi d Gamma rho(EFVar i A)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(EFVar i A)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_FVAR_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d A=liftN(SUC(d-1-i))0(source_readAt i A)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LEAF_READING_SHIFT THEN EXISTS_TAC `EFVar i A` THEN ASM_REWRITE_TAC[SOURCE_FVARLEAVES;MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_wscoped i A` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME];ALL_TAC] THEN
  UNDISCH_TAC `source_iotaGood S cval env phi d Gamma rho A` THEN
  REWRITE_TAC[SOURCE_IOTA_GOOD;SOURCE_CTXOKS;SOURCE_LEAVESGR;SOURCE_FVARLEAVES;MEM;PAIR_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC[`i0:num`;`ty:kexpr`] THEN DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `source_readAt i A` THEN ASM_REWRITE_TAC[INTERP_LIFTN];
      ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;
let source_iota_context_extension_theorems=[
 "SOURCE_IOTA_GOOD_WEAKEN",SOURCE_IOTA_GOOD_WEAKEN;
 "SOURCE_IOTA_GOOD_PREFIX",SOURCE_IOTA_GOOD_PREFIX;
 "SOURCE_IOTA_GOOD_ANNOTATED_LOOKUP",SOURCE_IOTA_GOOD_ANNOTATED_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE IOTA CONTEXT EXTENSION VERIFIED] %s\n%!" name)source_iota_context_extension_theorems;;
