(* The installed head applied to its actual fitting source arguments is
   the concrete graph leaf at the declared universe valuation. *)
open Con_leche;;
open Source_graph_rec_assignment;;
let SOURCE_STORED_GRAPH_FITTING_VALUE = prove
 (`!S cval env blocks g rd rows find p j q c fvs major phi rho us d e.
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find p 0 rows env in
   SetTheory S /\ source_nameNodup(MAP(\q. cv_name(FST q))rows) /\ source_nthOption rows j=SOME q /\
   source_getDefault(source_readClasses rd)j 0=c /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   getAppFn e=EConst(cv_name(FST q))us /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams(FST q))us)(\i. st_empty S)
    (source_recursorFields g fvs major)(MAP(\a. interp S next out(source_readAt d a)phi rho)(getAppArgs e)) ==>
   interp S next out(source_readAt d e)phi rho=
    source_graphRecursorLeaf S cval env blocks(Level_substFn phi(cv_lparams(FST q))us)(\i. st_empty S)g rd c fvs
      (MAP(\a. interp S next out(source_readAt d a)phi rho)(getAppArgs e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d e=mkAppN(EConst(cv_name(FST(q:constant_val#source_target_major#kexpr list)))us)
    (MAP(source_readAt d)(getAppArgs e))` SUBST1_TAC THENL
   [MP_TAC(AP_TERM `source_readAt d`(SPEC `e:kexpr`MKAPPN_GETAPP)) THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SPINE_INTERP_APPS;GSYM MAP_o;o_DEF] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_GRAPH_REC_INSTALLED_CONSTANT)))SOURCE_GRAPH_REC_INSTALLED_CONSTANT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SOURCE_GRAPH_RECURSOR_VALUE] THEN
  MATCH_MP_TAC SOURCE_RECURSOR_VALUE_APP THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_stored_graph_fitting_value_theorems=["SOURCE_STORED_GRAPH_FITTING_VALUE",SOURCE_STORED_GRAPH_FITTING_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GRAPH FITTING VALUE VERIFIED] %s\n%!" name)source_stored_graph_fitting_value_theorems;;
