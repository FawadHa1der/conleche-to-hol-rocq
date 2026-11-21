(* Literal source fields occurring among result indices retain their values,
   including the offset below common parameters and enclosing binders. *)
open Con_leche;;
open Source_generated_arguments;;
let SOURCE_MAP_MEMBER_EQUAL = prove
 (`!es:A list. !f g e. MAP f es=MAP g es /\ MEM e es ==> (f:A->B)e=g e`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;MEM;CONS_11] THEN ASM_MESON_TAC[]);;
let SOURCE_OFFSET_VARIABLE_VALUE = prove
 (`!values S cval env phi rho d i ty. i<LENGTH(values:V list) ==>
   interp S cval env(source_readAt(d+LENGTH values)(EFVar(d+i)ty))phi(source_consValues values rho)=EL i values`,
  SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES;SOURCE_BLOCK_HOLE_INDEX;SOURCE_CONS_VALUES_INDEX]);;
let SOURCE_RESULT_INDEX_FIELD_EQUAL = prove
 (`!S cval env phi rho d idxs xs ys i ty.
   LENGTH(xs:V list)=LENGTH ys /\ i<LENGTH xs /\ MEM(EFVar(d+i)ty)idxs /\
   MAP(\e. interp S cval env(source_readAt(d+LENGTH xs)e)phi(source_consValues xs rho))idxs=
   MAP(\e. interp S cval env(source_readAt(d+LENGTH ys)e)phi(source_consValues ys rho))idxs ==>
   EL i xs=EL i ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env(source_readAt(d+LENGTH(xs:V list))(EFVar(d+i)ty))phi(source_consValues xs rho)=EL i xs`
    ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_OFFSET_VARIABLE_VALUE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt(d+LENGTH(ys:V list))(EFVar(d+i)ty))phi(source_consValues ys rho)=EL i ys`
    ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_OFFSET_VARIABLE_VALUE THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`idxs:kexpr list`;
    `\e. interp S cval env(source_readAt(d+LENGTH(xs:V list))e)phi(source_consValues xs rho)`;
    `\e. interp S cval env(source_readAt(d+LENGTH(ys:V list))e)phi(source_consValues ys rho)`;
    `EFVar(d+i)ty`]SOURCE_MAP_MEMBER_EQUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];BETA_TAC THEN ASM_MESON_TAC[]]);;
let source_index_field_values_theorems=[
 "SOURCE_MAP_MEMBER_EQUAL",SOURCE_MAP_MEMBER_EQUAL;
 "SOURCE_OFFSET_VARIABLE_VALUE",SOURCE_OFFSET_VARIABLE_VALUE;
 "SOURCE_RESULT_INDEX_FIELD_EQUAL",SOURCE_RESULT_INDEX_FIELD_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEX FIELD VALUES VERIFIED] %s\n%!" name)source_index_field_values_theorems;;
