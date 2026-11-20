(* The semantic conditions used by the nested field induction persist
   through the actual normalized telescope binder. The raw annotated tail
   is typed using the checked equality of its original and normalized domains. *)
open Con_leche;;
open Source_recursive_product_access;;
open Source_nested_field_leaves;;
open Source_normal_telescope;;
open Source_type_context;;
let SOURCE_NESTED_RELATION_FRAME = new_definition
 `source_nestedRelationFrame S ctx w prog d rel <=>
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))) /\
   (~(w=0) ==> source_occPtFree S(source_closedOccurrence ctx prog d)rel) /\
   (!rho rho'. rel rho rho' ==> rel rho' rho) /\ (!rho rho'. rel rho rho' ==> rel rho rho)`;;
let SOURCE_NESTED_TYPED_ON = new_definition
 `source_nestedTypedOn S cval env phi rel d e <=> !rho rho'. rel rho rho' ==>
   source_framedTypeAt S cval env phi rho d e /\ source_framedTypeAt S cval env phi rho' d e`;;
let SOURCE_NESTED_RELATION_UNDER = prove
 (`!S cval env phi ctx w prog d rel A. source_nestedRelationFrame S ctx w prog d rel ==>
   source_nestedRelationFrame S ctx w prog(SUC d)(source_underBoth S cval env phi rel A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_RELATION_FRAME] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[LE];
    MATCH_MP_TAC SOURCE_RETAINED_BINDER_AGREEMENT THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC SOURCE_RETAINED_BINDER_PT_FREE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_UNDER_BOTH] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_UNDER_BOTH] THEN ASM_MESON_TAC[]]);;
let SOURCE_NESTED_TYPED_DOMAIN = prove
 (`!S cval env phi rel d A B. source_nestedTypedOn S cval env phi rel d(EForall A B) ==>
   source_nestedTypedOn S cval env phi rel d A`,
  REWRITE_TAC[SOURCE_NESTED_TYPED_ON] THEN MESON_TAC[SOURCE_FRAMED_TYPE_AT_DOMAIN]);;
let SOURCE_NESTED_TYPED_NORMAL = prove
 (`!S cval env phi rel r ctx fuel prog d A st q. SetTheory S /\ source_callsSound S cval env phi r /\
   source_nestedTypedOn S cval env phi rel d A /\ source_nestPos r env ctx fuel prog d 0 A st=INR q ==>
   source_nestedTypedOn S cval env phi rel d(FST(SND q)) /\
   (!rho rho'. rel rho rho' ==>
    interp S cval env(source_readAt d A)phi rho=interp S cval env(source_readAt d(FST(SND q)))phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_TYPED_ON] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_FRAMED_NEST_READING]);;
let SOURCE_NESTED_TYPED_OPEN_NORMAL = prove
 (`!S cval env phi rel r ctx fuel prog d A B st q. SetTheory S /\ source_callsSound S cval env phi r /\
   source_nestedTypedOn S cval env phi rel d(EForall A B) /\ source_nestPos r env ctx fuel prog d 0 A st=INR q ==>
   source_nestedTypedOn S cval env phi(source_underBoth S cval env phi rel(source_readAt d(FST(SND q))))
    (SUC d)(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel d A` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NESTED_TYPED_DOMAIN THEN EXISTS_TAC `B:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NESTED_TYPED_ON;SOURCE_UNDER_BOTH] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho d(EForall A B) /\
   source_framedTypeAt S cval env phi rho' d(EForall A B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d A)phi rho=interp S cval env(source_readAt d(FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))))phi rho /\
   interp S cval env(source_readAt d A)phi rho'=interp S cval env(source_readAt d(FST(SND q)))phi rho'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_MESON_TAC[SOURCE_FRAMED_NEST_READING;SOURCE_FRAMED_TYPE_AT_DOMAIN];ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_REWRITE_TAC[]);;
let source_nested_telescope_context_theorems=[
 "SOURCE_NESTED_RELATION_UNDER",SOURCE_NESTED_RELATION_UNDER;
 "SOURCE_NESTED_TYPED_DOMAIN",SOURCE_NESTED_TYPED_DOMAIN;
 "SOURCE_NESTED_TYPED_NORMAL",SOURCE_NESTED_TYPED_NORMAL;
 "SOURCE_NESTED_TYPED_OPEN_NORMAL",SOURCE_NESTED_TYPED_OPEN_NORMAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED TELESCOPE CONTEXT VERIFIED] %s\n%!" name)source_nested_telescope_context_theorems;;
