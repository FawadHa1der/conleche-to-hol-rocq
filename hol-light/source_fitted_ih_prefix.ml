(* The exact earlier values in a fitted generated IH list fit its earlier
   telescope. This is the sequential premise used by each named call. *)
open Con_leche;;
open Source_hole_spines;;
let SOURCE_SPINE_FIT_TAKE = prove
 (`!n fs S cval env phi rho xs. source_spineFit S cval env phi rho fs xs ==>
   source_spineFit S cval env phi rho(source_take n fs)(source_take n xs)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_TAKE;SOURCE_SPINE_FIT_NIL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `fs:kexpr list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_TAKE;NOT_SUC;SUC_SUB1] THEN
  ASM_MESON_TAC[]);;
let source_fitted_ih_prefix_theorems=["SOURCE_SPINE_FIT_TAKE",SOURCE_SPINE_FIT_TAKE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED IH PREFIX VERIFIED] %s\n%!" name)source_fitted_ih_prefix_theorems;;
