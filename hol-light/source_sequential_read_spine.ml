(* Exact source-position readings support sequential IH construction. *)
open Con_leche;;
open Source_sequential_spine;;
let SOURCE_READ_SPINE_FROM_FITTING_PREFIXES = prove
 (`!fs d S cval env phi rho values.
   LENGTH values=LENGTH fs /\
   (!i. i<LENGTH fs /\ source_spineFit S cval env phi rho(source_take i(source_readFields d fs))(source_take i values) ==>
    st_mem S(EL i values)(interp S cval env(source_readAt(d+i)(EL i fs))phi(source_consValues(source_take i values)rho))) ==>
   source_spineFit S cval env phi rho(source_readFields d fs)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_SPINE_FROM_FITTING_PREFIXES THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `EL i(source_readFields d fs)=source_readAt(d+i)(EL i fs)` SUBST1_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`d:num`;`i:num`;`EL i(fs:kexpr list)`]SOURCE_READ_FIELDS_NTH) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;SOURCE_READ_FIELDS_LENGTH;injectivity "option"];ASM_MESON_TAC[]]);;
let source_sequential_read_spine_theorems=["SOURCE_READ_SPINE_FROM_FITTING_PREFIXES",SOURCE_READ_SPINE_FROM_FITTING_PREFIXES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL READ SPINE VERIFIED] %s\n%!" name)source_sequential_read_spine_theorems;;
