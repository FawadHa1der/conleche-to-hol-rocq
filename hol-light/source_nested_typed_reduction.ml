(* Typed source contexts follow every actual normalizer binder depth.
   This supplies the retained-output grading used by the Pi induction. *)
open Con_leche;;
open Source_nested_telescope_context;;
open Source_positivity_red;;
let SOURCE_NESTED_TYPED_REDUCTION = prove
 (`!S cval env phi rel d e out. SetTheory S /\ source_nestedTypedOn S cval env phi rel d e /\
   source_redClaim S cval env phi d e out ==>
   source_nestedTypedOn S cval env phi rel d out /\
   (!rho rho'. rel rho rho' ==> interp S cval env(source_readAt d e)phi rho=interp S cval env(source_readAt d out)phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_TYPED_ON] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_RED]);;
let SOURCE_NESTED_TYPED_RETAINED = prove
 (`!S cval env phi rel r ctx fuel prog d kb e st q. SetTheory S /\ source_callsSound S cval env phi r /\
   source_nestedTypedOn S cval env phi rel d e /\ source_nestPos r env ctx fuel prog d kb e st=INR q ==>
   source_nestedTypedOn S cval env phi rel d(FST(SND q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d e(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_POS_RED THEN MAP_EVERY EXISTS_TAC
     [`fuel:num`;`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`kb:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_NESTED_TYPED_REDUCTION]]);;
let SOURCE_NESTED_TYPED_OPEN = prove
 (`!S cval env phi rel d A B. source_nestedTypedOn S cval env phi rel d(EForall A B) ==>
   source_nestedTypedOn S cval env phi(source_underBoth S cval env phi rel(source_readAt d A))
    (SUC d)(source_inst1(EFVar d A)0 B)`,
  REWRITE_TAC[SOURCE_NESTED_TYPED_ON;SOURCE_UNDER_BOTH] THEN
  MESON_TAC[SOURCE_FRAMED_TYPE_AT_OPEN]);;
let source_nested_typed_reduction_theorems=[
 "SOURCE_NESTED_TYPED_REDUCTION",SOURCE_NESTED_TYPED_REDUCTION;
 "SOURCE_NESTED_TYPED_RETAINED",SOURCE_NESTED_TYPED_RETAINED;
 "SOURCE_NESTED_TYPED_OPEN",SOURCE_NESTED_TYPED_OPEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED TYPED REDUCTION VERIFIED] %s\n%!" name)source_nested_typed_reduction_theorems;;
