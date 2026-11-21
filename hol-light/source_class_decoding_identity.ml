(* Equal tagged majors retain the same class and index even when source
   constructor payloads are erased. Positive-sort payloads are injective. *)
open Con_leche;;
open Source_class_graph;;
open Source_stored_injection_law;;
let SOURCE_CLASS_DECODING_EQUALITY = prove
 (`!S count data levels params member u k j xs l j' ys.
   SetTheory S /\ source_classDecoded S count data levels params member u(k,(j,xs)) /\
   source_classDecoded S count data levels params member u(l,(j',ys)) ==>
   k=l /\ ?i. st_mem S i(source_classIndexSpace S data levels params member k) /\
    source_classFit S data levels params member k i j xs /\
    source_classFit S data levels params member k i j' ys /\
    source_lfpInjection(data k)(levels k)(member k)j xs=
     source_lfpInjection(data k)(levels k)(member k)j' ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_DECODED;FST;SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:V` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i':V` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL[`st_core S`;`k:num`;`l:num`;`i:V`;`i':V`;
    `source_lfpInjection((data:num->source_lfp_datum)k)((levels:num->kname->num)k)((member:num->num)k)j xs`;
    `source_lfpInjection((data:num->source_lfp_datum)l)((levels:num->kname->num)l)((member:num->num)l)j' ys`]
    SOURCE_UNION_TAGGED_INJ) THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `i':V` THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_DECODING_NONZERO = prove
 (`!S count data levels params member u k j xs l j' ys.
   SetTheory S /\ source_lfpInjectionLaw S(data k) /\ ~(source_lfpLevel(data k)(levels k)=0) /\
   source_classDecoded S count data levels params member u(k,(j,xs)) /\
   source_classDecoded S count data levels params member u(l,(j',ys)) ==>
   (k,(j,xs))=(l,(j',ys))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`u:V`;`k:num`;`j:num`;`xs:V list`;
    `l:num`;`j':num`;`ys:V list`]SOURCE_CLASS_DECODING_EQUALITY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:V` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[SOURCE_STORED_INJECTION_INJECTIVE]);;
let source_class_decoding_identity_theorems=[
 "SOURCE_CLASS_DECODING_EQUALITY",SOURCE_CLASS_DECODING_EQUALITY;
 "SOURCE_CLASS_DECODING_NONZERO",SOURCE_CLASS_DECODING_NONZERO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS DECODING IDENTITY VERIFIED] %s\n%!" name)source_class_decoding_identity_theorems;;
