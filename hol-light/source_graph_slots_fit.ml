(* A graded nonpoint application exposes the concrete recursor's exact
   dependent input domains; no external argument-fit witness is needed. *)
open Con_leche;;
open Source_graph_recursor_value;;
open Source_hole_slots;;
let SOURCE_GRAPH_RECURSOR_SLOTS_FIT = prove
 (`!S cval env blocks phi rho g rd c fvs major values.
   SetTheory S /\ LENGTH(values:V list)=LENGTH(source_recursorFields g fvs major) /\
   spine_slots S(source_graphRecursorValue S cval env blocks phi rho g rd c fvs major)values /\
   ~(spine_apps S(source_graphRecursorValue S cval env blocks phi rho g rd c fvs major)values=st_pt S) ==>
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)values /\
   spine_apps S(source_graphRecursorValue S cval env blocks phi rho g rd c fvs major)values=
    source_graphRecursorLeaf S cval env blocks phi rho g rd c fvs values`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GRAPH_RECURSOR_VALUE;SOURCE_RECURSOR_VALUE] THEN
  MATCH_ACCEPT_TAC SOURCE_HOLE_SLOTS_APP);;
let source_graph_slots_fit_theorems=["SOURCE_GRAPH_RECURSOR_SLOTS_FIT",SOURCE_GRAPH_RECURSOR_SLOTS_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRAPH SLOTS FIT VERIFIED] %s\n%!" name)source_graph_slots_fit_theorems;;
