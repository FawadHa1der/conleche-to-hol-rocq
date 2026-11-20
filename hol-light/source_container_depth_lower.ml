(* The root-stack reset lowers only the N2 occurrence boundary; all
   universe and telescope results of the executed instance check persist. *)
open Con_leche;;
open Source_nest_context;;
let SOURCE_NEST_OCC_UPPER_MONO = prove
 (`!e names lo hi hi'. hi<=hi' /\ source_nestOcc names lo hi e ==> source_nestOcc names lo hi' e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_NEST_OCC] THEN MESON_TAC[LTE_TRANS]);;
let SOURCE_NEST_INST_TYPE_LOWER = prove
 (`!ctx hi lo key ni ty. lo<=hi /\ source_nestInstType ctx hi key=INR(ni,ty) ==>
   source_nestInstType ctx lo key=INR(ni,ty)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_INST_TYPE;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;
    injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[EX_MEM;SOURCE_NEST_OCC_UPPER_MONO]);;
let source_container_depth_lower_theorems=[
 "SOURCE_NEST_OCC_UPPER_MONO",SOURCE_NEST_OCC_UPPER_MONO;
 "SOURCE_NEST_INST_TYPE_LOWER",SOURCE_NEST_INST_TYPE_LOWER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER DEPTH LOWER VERIFIED] %s\n%!" name)source_container_depth_lower_theorems;;
