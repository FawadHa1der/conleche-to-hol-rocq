(* The actual generated call relation is restricted to the fitted tagged
   domain. Separation gives predecessor closure without an extra oracle. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_fitted_class_union;;
let SOURCE_FITTED_CLASS_PREDECESSORS = new_definition
 `source_fittedClassPredecessors S count data levels params member calls e=
   c_sep(st_core S)(source_fittedClassUnion S count data levels params member)
    (calls(FST e)(FST(SND e))(SND(SND e)))`;;
let SOURCE_FITTED_CLASS_PREDECESSORS_MEMBER = prove
 (`!S count data levels params member calls e v. SetTheory S ==>
   (st_mem S v(source_fittedClassPredecessors S count data levels params member calls e) <=>
    st_mem S v(source_fittedClassUnion S count data levels params member) /\
    calls(FST e)(FST(SND e))(SND(SND e))v)`,
  SIMP_TAC[SOURCE_FITTED_CLASS_PREDECESSORS;st_mem;C_MEM_SEP;GSYM SET_THEORY]);;
let SOURCE_FITTED_CLASS_PREDECESSORS_SUBSET = prove
 (`!S count data levels params member calls e. SetTheory S ==>
   c_subset(st_core S)(source_fittedClassPredecessors S count data levels params member calls e)
    (source_fittedClassUnion S count data levels params member)`,
  REWRITE_TAC[SOURCE_FITTED_CLASS_PREDECESSORS;SET_THEORY] THEN SIMP_TAC[C_SEP_SUBSET]);;
let source_fitted_class_graph_theorems=[
 "SOURCE_FITTED_CLASS_PREDECESSORS_MEMBER",SOURCE_FITTED_CLASS_PREDECESSORS_MEMBER;
 "SOURCE_FITTED_CLASS_PREDECESSORS_SUBSET",SOURCE_FITTED_CLASS_PREDECESSORS_SUBSET];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CLASS GRAPH VERIFIED] %s\n%!" name)source_fitted_class_graph_theorems;;
