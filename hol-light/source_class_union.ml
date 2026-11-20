(* The finite graph universe uses each class's recorded frozen index
   telescope, universe instance and carrier. No common index universe or
   injectivity of proof-valued index tuples is assumed. *)
open Con_leche;;
open Source_union_rec;;
open Source_stored_lfp_data;;
open Source_field_towers;;
let SOURCE_CLASS_INDEX_SPACE = new_definition
 `source_classIndexSpace S data levels params member (c:num)=
   source_lfpIndexSpace S(data c)(levels c)(params c)(member c)`;;
let SOURCE_CLASS_CARRIER = new_definition
 `source_classCarrier S data levels params member (c:num)=
   source_lfpCarrier S(data c)(levels c)(params c)(member c)`;;
let SOURCE_CLASS_POINT = new_definition
 `source_classPoint S data levels member (c:num) indices=
   source_tupW S(source_lfpIndexLevel(data c)(levels c)(member c))indices`;;
let SOURCE_CLASS_UNION = new_definition
 `source_classUnion S count data levels params member=c_unionSet(st_core S)count
   (source_classIndexSpace S data levels params member)(source_classCarrier S data levels params member)`;;
let SOURCE_CLASS_INDEX_MEMBER = prove
 (`!S data levels params member c indices.
   SetTheory S /\ source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))
    (levels c)(params c)(source_lfpIndices(data c)(member c))indices ==>
   st_mem S(source_classPoint S data levels member c indices)(source_classIndexSpace S data levels params member c)`,
  REWRITE_TAC[SOURCE_CLASS_POINT;SOURCE_CLASS_INDEX_SPACE;SOURCE_LFP_INDEX_SPACE] THEN
  MESON_TAC[SOURCE_FIELD_TOWER_MEMBERS]);;
let SOURCE_CLASS_UNION_MEMBER = prove
 (`!S count data levels params member c indices x.
   SetTheory S /\ c<count /\
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))
    (levels c)(params c)(source_lfpIndices(data c)(member c))indices /\
   st_mem S x(st_app S(source_classCarrier S data levels params member c)(source_classPoint S data levels member c indices)) ==>
   st_mem S(c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)x)
    (source_classUnion S count data levels params member)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(source_classPoint S data levels member c indices)(source_classIndexSpace S data levels params member c)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CLASS_INDEX_MEMBER];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_UNION;st_mem] THEN MATCH_MP_TAC SOURCE_UNION_TAGGED_MEMBER THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem;GSYM st_app]);;
let SOURCE_CLASS_UNION_VALUES = prove
 (`!S count data levels params member u. SetTheory S ==>
   (st_mem S u(source_classUnion S count data levels params member) <=>
    ?c indices x. c<count /\
     source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))
      (levels c)(params c)(source_lfpIndices(data c)(member c))indices /\
     st_mem S x(st_app S(source_classCarrier S data levels params member c)(source_classPoint S data levels member c indices)) /\
     u=c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLASS_UNION;st_mem;SOURCE_UNION_SET_MEMBER;GSYM st_app;GSYM SET_THEORY] THEN
  REWRITE_TAC[GSYM st_mem;SOURCE_CLASS_INDEX_SPACE;SOURCE_LFP_INDEX_SPACE] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN REWRITE_TAC[SOURCE_CLASS_POINT] THEN MESON_TAC[]);;
let source_class_union_theorems=[
 "SOURCE_CLASS_INDEX_MEMBER",SOURCE_CLASS_INDEX_MEMBER;
 "SOURCE_CLASS_UNION_MEMBER",SOURCE_CLASS_UNION_MEMBER;
 "SOURCE_CLASS_UNION_VALUES",SOURCE_CLASS_UNION_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS UNION VERIFIED] %s\n%!" name)source_class_union_theorems;;
