(* Positive telescope fields preserve fitting argument spines across related
   hole assignments. These are model lemmas, not additional source guards. *)
open Con_leche;;
open Source_hole_frames;;
let SOURCE_UNDER_TELE = new_recursive_definition list_RECURSION
 `(!S cval env phi r. source_underTele S cval env phi r []=r) /\
  (!S cval env phi r A fs. source_underTele S cval env phi r(CONS A fs)=
    source_underTele S cval env phi(source_underRel S cval env phi r A)fs)`;;
let SOURCE_SPINE_FIT = new_recursive_definition list_RECURSION
 `(!S cval env phi rho vs. source_spineFit S cval env phi rho [] vs <=> vs=[]) /\
  (!S cval env phi rho A fs vs. source_spineFit S cval env phi rho(CONS A fs)vs <=>
    match vs with [] -> F | CONS x xs -> st_mem S x(interp S cval env A phi rho) /\
      source_spineFit S cval env phi(vpush x rho)fs xs)`;;
let SOURCE_CONS_VALUES = new_recursive_definition list_RECURSION
 `(!rho:num->V. source_consValues [] rho=rho) /\
  (!x xs rho:num->V. source_consValues(CONS x xs)rho=source_consValues xs(vpush x rho))`;;
let SOURCE_TELE_MONO = new_recursive_definition list_RECURSION
 `(!S cval env phi r. source_teleMono S cval env phi r [] <=> T) /\
  (!S cval env phi r A fs. source_teleMono S cval env phi r(CONS A fs) <=>
   source_monoOn S cval env phi r A /\ source_teleMono S cval env phi(source_underRel S cval env phi r A)fs)`;;
let SOURCE_HOLE_ON = new_definition
 `source_holeOn S(r:(num->V)->(num->V)->bool)h n <=> !rho rho'. r rho rho' ==> !vs.
   LENGTH vs=n ==> source_subsetV S(spine_apps S(rho h)vs)(spine_apps S(rho' h)vs)`;;
let SOURCE_SPINE_FIT_NIL = prove
 (`(!S cval env phi rho. source_spineFit S cval env phi rho [] [] <=> T) /\
   (!S cval env phi rho A fs. source_spineFit S cval env phi rho(CONS A fs)[] <=> F)`,
  REWRITE_TAC[SOURCE_SPINE_FIT]);;
let SOURCE_SPINE_FIT_CONS = prove
 (`(!S cval env phi rho x xs. source_spineFit S cval env phi rho [](CONS x xs) <=> F) /\
   (!S cval env phi rho A fs x xs. source_spineFit S cval env phi rho(CONS A fs)(CONS x xs) <=>
    st_mem S x(interp S cval env A phi rho) /\ source_spineFit S cval env phi(vpush x rho)fs xs)`,
  REWRITE_TAC[SOURCE_SPINE_FIT;distinctness "list"]);;
let SOURCE_SPINE_FIT_LENGTH = prove
 (`!fs S cval env phi rho vs. source_spineFit S cval env phi rho fs vs ==> LENGTH vs=LENGTH fs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPINE_FIT] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LENGTH];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `vs:V list`(cases "list")) THEN
    ASM_REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;LENGTH] THEN ASM_MESON_TAC[]]);;
let SOURCE_UNDER_TELE_VALUES = prove
 (`!fs S cval env phi r rho rho' vs. r rho rho' /\ source_spineFit S cval env phi rho fs vs ==>
   source_underTele S cval env phi r fs(source_consValues vs rho)(source_consValues vs rho')`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPINE_FIT;SOURCE_UNDER_TELE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_VALUES];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `vs:V list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_UNDER_TELE;SOURCE_CONS_VALUES] THEN
    STRIP_TAC THEN ASM_MESON_TAC[SOURCE_UNDER_REL]]);;
let SOURCE_SPINE_FIT_MONO = prove
 (`!fs S cval env phi r. source_teleMono S cval env phi r fs ==> !rho rho' vs.
   r rho rho' /\ source_spineFit S cval env phi rho fs vs ==> source_spineFit S cval env phi rho' fs vs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPINE_FIT;SOURCE_TELE_MONO] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TELE_MONO] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `vs:V list`(cases "list")) THEN REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_MONO_ON;SOURCE_SUBSET_V];
      ASM_MESON_TAC[SOURCE_UNDER_REL]]]);;
let SOURCE_HOLE_ON_UNDER = prove
 (`!S cval env phi r h n A. source_holeOn S r h n ==>
   source_holeOn S(source_underRel S cval env phi r A)(SUC h)n`,
  REWRITE_TAC[SOURCE_HOLE_ON;SOURCE_UNDER_REL] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[vpush] THEN ASM_MESON_TAC[]);;
let SOURCE_CONST_MAP_READING = prove
 (`!es S cval env phi r rho rho'. ALL(source_constOn S cval env phi r)es /\ r rho rho' ==>
   MAP(\e. interp S cval env e phi rho)es=MAP(\e. interp S cval env e phi rho')es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CONS_11] THEN ASM_MESON_TAC[SOURCE_CONST_ON]);;
let SOURCE_MONO_ON_HOLE_APP = prove
 (`!S cval env phi r h es. source_holeOn S r h(LENGTH es) /\ ALL(source_constOn S cval env phi r)es ==>
   source_monoOn S cval env phi r(mkAppN(EBVar h)es)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_MONO_ON] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SPINE_INTERP_APPS;interp] THEN
  SUBGOAL_THEN `MAP(\e. interp S cval env e phi rho)es=MAP(\e. interp S cval env e phi rho')es` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONST_MAP_READING];
    ASM_MESON_TAC[SOURCE_HOLE_ON;LENGTH_MAP]]);;
let source_hole_spines_theorems = [
 "SOURCE_SPINE_FIT_NIL",SOURCE_SPINE_FIT_NIL;
 "SOURCE_SPINE_FIT_CONS",SOURCE_SPINE_FIT_CONS;
 "SOURCE_SPINE_FIT_LENGTH",SOURCE_SPINE_FIT_LENGTH;
 "SOURCE_UNDER_TELE_VALUES",SOURCE_UNDER_TELE_VALUES;
 "SOURCE_SPINE_FIT_MONO",SOURCE_SPINE_FIT_MONO;
 "SOURCE_HOLE_ON_UNDER",SOURCE_HOLE_ON_UNDER;
 "SOURCE_CONST_MAP_READING",SOURCE_CONST_MAP_READING;
 "SOURCE_MONO_ON_HOLE_APP",SOURCE_MONO_ON_HOLE_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE SPINES VERIFIED] %s\n%!" name)source_hole_spines_theorems;;
