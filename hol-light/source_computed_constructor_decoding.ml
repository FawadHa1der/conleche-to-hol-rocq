(* An actual computed constructor with its complete stored fit supplies
   the graph decoder witness, including proposition-valued injections. *)
open Con_leche;;
open Source_class_graph;;
let SOURCE_CLASS_COMPUTED_DECODING = prove
 (`!S count data levels params member c j xs indices v.
   SetTheory S /\ c<count /\
   source_classFit S data levels params member c(source_classPoint S data levels member c indices)j xs /\
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)(params c)
    (source_lfpIndices(data c)(member c))indices /\
   v=source_lfpInjection(data c)(levels c)(member c)j xs ==>
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)v)(c,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_CLASS_DECODED_TAG] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_FIT_BOUND THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`levels:num->kname->num`;`params:num->num->V`;
      `source_classPoint S data levels member c indices`;`xs:V list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CLASS_INDEX_MEMBER THEN ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_COMPUTED_DECODING = prove
 (`!S count data levels params member c D psi frame m j xs indices v.
   SetTheory S /\ c<count /\ data c=D /\ levels c=psi /\ params c=frame /\ member c=m /\
   source_lfpFit S D psi frame(source_lfpCarrier S D psi frame)m
    (source_tupW S(source_lfpIndexLevel D psi m)indices)j xs /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi frame(source_lfpIndices D m)indices /\
   v=source_lfpInjection D psi m j xs ==>
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)v)(c,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLASS_COMPUTED_DECODING THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_FIT;SOURCE_CLASS_POINT]);;
let source_computed_constructor_decoding_theorems=[
 "SOURCE_CLASS_COMPUTED_DECODING",SOURCE_CLASS_COMPUTED_DECODING;
 "SOURCE_LFP_COMPUTED_DECODING",SOURCE_LFP_COMPUTED_DECODING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE COMPUTED CONSTRUCTOR DECODING VERIFIED] %s\n%!" name)source_computed_constructor_decoding_theorems;;
