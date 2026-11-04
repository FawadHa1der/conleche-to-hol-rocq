(* The accepted Iff recursor, used at Prop, forces equality of inhabited
   propositions. Only its type is used; no reduction rule is assumed. *)
open Con_leche;;
open Source_logic_values;;
let SOURCE_IFF_VALUE = new_definition `source_iffValue S iff A B=st_app S (st_app S iff A) B`;;
let SOURCE_IFF_INTRO_VALUE = new_definition
 `source_iffIntroValue S intro A B f g=st_app S (st_app S (st_app S (st_app S intro A) B) f) g`;;
let SOURCE_IFF_INTRO_TYPE = new_definition
 `source_iffIntroType S iff=st_piV S (st_typeU S 0)(\A. st_piV S (st_typeU S 0)(\B.
   st_piV S (st_piV S A (\x:V. B))(\f:V. st_piV S (st_piV S B (\x:V. A))(\g:V. source_iffValue S iff A B))))`;;
let SOURCE_IFF_MINOR_TYPE = new_definition
 `source_iffMinorType S intro A B motive=st_piV S (st_piV S A (\x:V. B))(\f.
   st_piV S (st_piV S B (\x:V. A))(\g. st_app S motive(source_iffIntroValue S intro A B f g)))`;;
let SOURCE_IFF_REC_TYPE = new_definition
 `source_iffRecType S iff intro=st_piV S (st_typeU S 0)(\A. st_piV S (st_typeU S 0)(\B.
   st_piV S (st_piV S (source_iffValue S iff A B)(\h:V. st_typeU S 0))(\motive.
    st_piV S (source_iffMinorType S intro A B motive)(\minor:V.
     st_piV S (source_iffValue S iff A B)(\h. st_app S motive h)))))`;;
let SOURCE_PROPEXT_TYPE = new_definition
 `source_propextType S iff=st_piV S (st_typeU S 0)(\A. st_piV S (st_typeU S 0)(\B.
   st_piV S (source_iffValue S iff A B)(\h:V. st_eqv S A B)))`;;
let sp_apply s f a = BETA_RULE(MATCH_MP ST_APP_MEM_PIV_ALL (CONJ s (CONJ f a)));;
let SOURCE_IFF_INTRO_MEMBER = prove
 (`!S iff intro A B f g. SetTheory S /\ st_mem S intro(source_iffIntroType S iff) /\
   st_mem S A(st_typeU S 0) /\ st_mem S B(st_typeU S 0) /\
   st_mem S f(st_piV S A(\x:V. B)) /\ st_mem S g(st_piV S B(\x:V. A)) ==>
   st_mem S (source_iffIntroValue S intro A B f g)(source_iffValue S iff A B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IFF_INTRO_VALUE] THEN
  let head=REWRITE_RULE[SOURCE_IFF_INTRO_TYPE] (ASSUME `st_mem S intro(source_iffIntroType S iff)`) in
  MATCH_ACCEPT_TAC(List.fold_left (sp_apply (ASSUME `SetTheory S`)) head
   [ASSUME `st_mem S A(st_typeU S 0)`; ASSUME `st_mem S B(st_typeU S 0)`;
    ASSUME `st_mem S f(st_piV S A(\x:V. B))`; ASSUME `st_mem S g(st_piV S B(\x:V. A))`]));;
let SOURCE_IFF_EQUALITY = prove
 (`!S iff intro recursor A B h. SetTheory S /\ st_mem S intro(source_iffIntroType S iff) /\
   st_mem S recursor(source_iffRecType S iff intro) /\ st_mem S A(st_typeU S 0) /\
   st_mem S B(st_typeU S 0) /\ st_mem S h(source_iffValue S iff A B) ==> A=B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `motive=st_lamV S (source_iffValue S iff A B)(\h:V. st_eqv S A B)` THEN
  SUBGOAL_THEN `st_mem S motive(st_piV S (source_iffValue S iff A B)(\h:V. st_typeU S 0))` ASSUME_TAC THENL
   [EXPAND_TAC "motive" THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[SOURCE_EQV_TYPEU; ST_ISTY_TYPEU]; ALL_TAC] THEN
  ABBREV_TAC `minor=st_lamV S (st_piV S A(\x:V. B))(\f:V. st_lamV S (st_piV S B(\x:V. A))(\g:V. st_pt S))` THEN
  SUBGOAL_THEN `st_mem S minor(source_iffMinorType S intro A B motive)` ASSUME_TAC THENL
   [EXPAND_TAC "minor" THEN REWRITE_TAC[SOURCE_IFF_MINOR_TYPE] THEN MATCH_MP_TAC ST_LAMV_MEM THEN
    ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `f:V` THEN DISCH_TAC THEN MATCH_MP_TAC ST_LAMV_MEM THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!g. st_mem S g(st_piV S B(\x:V. A)) ==>
      st_app S motive(source_iffIntroValue S intro A B f g)=st_eqv S A B` ASSUME_TAC THENL
     [X_GEN_TAC `g:V` THEN DISCH_TAC THEN EXPAND_TAC "motive" THEN MATCH_MP_TAC ST_APP_LAMV_ALL THEN
      ASM_MESON_TAC[SOURCE_IFF_INTRO_MEMBER]; ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_LOGIC_EQV_ISTY] THEN X_GEN_TAC `g:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `A:V=B` SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_PROP_ARROWS_EQUAL]; ASM_SIMP_TAC[ST_MEM_EQV_REFL]];
    ALL_TAC] THEN
  let head=REWRITE_RULE[SOURCE_IFF_REC_TYPE] (ASSUME `st_mem S recursor(source_iffRecType S iff intro)`) in
  MP_TAC(List.fold_left (sp_apply (ASSUME `SetTheory S`)) head
   [ASSUME `st_mem S A(st_typeU S 0)`; ASSUME `st_mem S B(st_typeU S 0)`;
    ASSUME `st_mem S motive(st_piV S (source_iffValue S iff A B)(\h:V. st_typeU S 0))`;
    ASSUME `st_mem S minor(source_iffMinorType S intro A B motive)`;
    ASSUME `st_mem S h(source_iffValue S iff A B)`]) THEN
  EXPAND_TAC "motive" THEN ASM_SIMP_TAC[ST_APP_LAMV_ALL] THEN ASM_MESON_TAC[ST_EQ_OF_MEM_EQV]);;
let SOURCE_PROPEXT_MEMBER = prove
 (`!S iff intro recursor. SetTheory S /\ st_mem S intro(source_iffIntroType S iff) /\
   st_mem S recursor(source_iffRecType S iff intro) ==> st_mem S (st_pt S)(source_propextType S iff)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROPEXT_TYPE] THEN
  MATCH_MP_TAC SOURCE_POINT_PI THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `A:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_POINT_PI THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `B:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_POINT_PI THEN ASM_SIMP_TAC[SOURCE_LOGIC_EQV_ISTY] THEN X_GEN_TAC `h:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `A:V=B` SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_IFF_EQUALITY]; ASM_SIMP_TAC[ST_MEM_EQV_REFL]]);;
let source_propext_values_theorems = [
 "SOURCE_IFF_INTRO_MEMBER",SOURCE_IFF_INTRO_MEMBER;
 "SOURCE_IFF_EQUALITY",SOURCE_IFF_EQUALITY;
 "SOURCE_PROPEXT_MEMBER",SOURCE_PROPEXT_MEMBER];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROPEXT VALUES VERIFIED] %s\n%!" name) source_propext_values_theorems;;
