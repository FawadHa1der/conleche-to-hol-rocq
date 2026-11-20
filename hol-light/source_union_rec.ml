(* Exact SetModel/UnionRec.lean disjoint union. Class and index tags use
   Kuratowski pairs, including when a family payload lies in Prop. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_omega;;
open Set_theory_family;;
open Set_model_taggedsum;;
open Set_theory_tuple;;
let c_unionTagged = new_definition
 `c_unionTagged (C:A set_core) c i x=c_kpair C(c_vnat C c)(c_kpair C i x)`;;
let c_unionSet = new_definition
 `c_unionSet (C:A set_core) k is X=c_sigmaPairs C
   (c_sep C(c_omega C)(\c. ?n. n<k /\ c=c_vnat C n))
   (c_natFibre C(\c. c_sigmaPairs C(is c)(\i. c_app C(X c)i)))`;;
let SOURCE_UNION_TAGGED_INJ = prove
 (`!C c d i j x y. SetTheoryCore(C:A set_core) /\
   c_unionTagged C c i x=c_unionTagged C d j y ==> c=d /\ i=j /\ x=y`,
  REWRITE_TAC[c_unionTagged] THEN MESON_TAC[C_KPAIR_INJ;C_VNAT_INJ]);;
let SOURCE_UNION_SET_MEMBER = prove
 (`!C k is X u. SetTheoryCore(C:A set_core) ==>
   (c_mem C u(c_unionSet C k is X) <=>
    ?c i x. c<k /\ c_mem C i(is c) /\ c_mem C x(c_app C(X c)i) /\ u=c_unionTagged C c i x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[c_unionSet;C_MEM_SIGMA_PAIRS;C_MEM_SEP] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:A`(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `?c. c<k /\ t=c_vnat (C:A set_core)c` (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `?i x. c_mem (C:A set_core)i((is:num->A)c) /\ c_mem C x(c_app C((X:num->A)c)i) /\ p=c_kpair C i x`
      (X_CHOOSE_THEN `i:A`(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)) THENL
     [UNDISCH_TAC `c_mem (C:A set_core)p(c_natFibre C(\c. c_sigmaPairs C(is c)(\i. c_app C(X c)i))t)` THEN
      ASM_SIMP_TAC[C_NATFIBRE_VNAT;C_MEM_SIGMA_PAIRS] THEN ASM_MESON_TAC[C_VNAT_INJ];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`c:num`;`i:A`;`x:A`] THEN ASM_REWRITE_TAC[c_unionTagged] THEN ASM_MESON_TAC[C_VNAT_INJ];
    DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `i:A`(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC[`c_vnat (C:A set_core)c`;`c_kpair (C:A set_core)i x`] THEN
    ASM_SIMP_TAC[C_VNAT_MEM_OMEGA;C_NATFIBRE_VNAT;C_MEM_SIGMA_PAIRS;c_unionTagged] THEN
    ASM_MESON_TAC[]]);;
let SOURCE_UNION_TAGGED_MEMBER = prove
 (`!C k is X c i x. SetTheoryCore(C:A set_core) /\ c<k /\ c_mem C i(is c) /\
   c_mem C x(c_app C(X c)i) ==> c_mem C(c_unionTagged C c i x)(c_unionSet C k is X)`,
  MESON_TAC[SOURCE_UNION_SET_MEMBER]);;
let SOURCE_UNION_SET_MONOTONE = prove
 (`!C k is X Y. SetTheoryCore(C:A set_core) /\ c_tupleLe C k is X Y ==>
   c_subset C(c_unionSet C k is X)(c_unionSet C k is Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_subset] THEN
  ASM_SIMP_TAC[SOURCE_UNION_SET_MEMBER] THEN
  ASM_MESON_TAC[c_tupleLe;c_famLe;c_subset]);;
let source_union_rec_theorems=[
 "SOURCE_UNION_TAGGED_INJ",SOURCE_UNION_TAGGED_INJ;
 "SOURCE_UNION_SET_MEMBER",SOURCE_UNION_SET_MEMBER;
 "SOURCE_UNION_TAGGED_MEMBER",SOURCE_UNION_TAGGED_MEMBER;
 "SOURCE_UNION_SET_MONOTONE",SOURCE_UNION_SET_MONOTONE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE UNION REC VERIFIED] %s\n%!" name)source_union_rec_theorems;;
