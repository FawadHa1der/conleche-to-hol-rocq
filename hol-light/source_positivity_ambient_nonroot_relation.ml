(* Positive occurrence owners keep their exact ambient substitution.
   This converts the checked endpoint tags without changing any datum. *)
open Con_leche;;
open Source_positivity_graph_relation;;
open Source_positivity_ambient_graph_relation;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
let SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_NONROOT = prove
 (`!S cval env phi rootPhi ctx blocks current rows initial dt target
   count data levels classParams member r compareEnv p tys majors b m idx y u.
   ~(b=0) ==>
   (source_posAmbientCheckedClassTag S cval env phi rootPhi ctx blocks current rows initial dt target
     count data levels classParams member r compareEnv p tys majors b m idx y u <=>
    source_posCheckedClassTag S cval env phi ctx blocks current rows initial dt target
     count data levels classParams member r compareEnv p tys majors b m idx y u)`,
  SIMP_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG;SOURCE_POS_CHECKED_CLASS_TAG;
   SOURCE_POS_AMBIENT_LEVELS_NONROOT]);;
let SOURCE_POS_AMBIENT_CLAUSE_NONROOT = prove
 (`!S cval env phi rootPhi ctx blocks current rows initial dt target b.
   ~(b=0) ==>
   source_posAmbientClause S cval env phi rootPhi ctx blocks current rows initial dt target b=
   source_posClause S cval env phi ctx blocks current rows initial dt target b`,
  SIMP_TAC[SOURCE_POS_AMBIENT_CLAUSE;SOURCE_POS_CLAUSE;SOURCE_POS_AMBIENT_LEVELS_NONROOT]);;
let source_positivity_ambient_nonroot_relation_theorems=[
 "SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_NONROOT",SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_NONROOT;
 "SOURCE_POS_AMBIENT_CLAUSE_NONROOT",SOURCE_POS_AMBIENT_CLAUSE_NONROOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT NONROOT RELATION VERIFIED] %s\n%!" name)source_positivity_ambient_nonroot_relation_theorems;;
