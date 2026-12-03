(* Visible former non-propositional guards agree with their semantic
   result levels. Nonformer installation preserves this metadata fact. *)
open Con_leche;;

open Source_value_install;;
open Source_block_metadata;;
open Source_rec_store;;
open Source_iota;;
open Source_former_results;;
let SOURCE_CONSTANT_SORT_GUARD = new_definition
 `source_constantSortGuard ci <=> !cv caps. ci=CIIndAll cv caps ==> !us phi. source_capsNeverZero(cv_lparams cv)us caps /\ LENGTH(cv_lparams cv)=LENGTH us ==>
   ~(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_formerSort cv)=0)`;;
let SOURCE_SORT_GUARD_STATE = new_definition
 `source_sortGuardState env <=> !n ci. Env_find env n=SOME ci ==> source_constantSortGuard ci`;;
let SOURCE_CONSTANT_SORT_FORMER = prove
 (`!cv caps. source_constantSortGuard(CIIndAll cv caps) <=> (!us phi. source_capsNeverZero(cv_lparams cv)us caps /\ LENGTH(cv_lparams cv)=LENGTH us ==>
   ~(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_formerSort cv)=0))`,
  REWRITE_TAC[SOURCE_CONSTANT_SORT_GUARD;injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_CONSTANT_SORT_OTHER = prove
 (`(!cv. source_constantSortGuard(CIAxiom cv)) /\
   (!cv value hint. source_constantSortGuard(CIDefn cv value hint)) /\
   (!cv. source_constantSortGuard(CIThm cv)) /\
   (!cv np nf. source_constantSortGuard(CICtor cv np nf)) /\
   (!cv mi rp rules. source_constantSortGuard(CIRec cv mi rp rules))`,
  REWRITE_TAC[SOURCE_CONSTANT_SORT_GUARD;distinctness "constant_info"]);;
let SOURCE_SORT_GUARD_EMPTY = prove
 (`source_sortGuardState Env_empty`,
  REWRITE_TAC[SOURCE_SORT_GUARD_STATE;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_SORT_GUARD_LOOKUP = prove
 (`!env n cv caps us phi. source_sortGuardState env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   source_capsNeverZero(cv_lparams cv)us caps /\ LENGTH(cv_lparams cv)=LENGTH us ==>
   ~(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_formerSort cv)=0)`,
  MESON_TAC[SOURCE_SORT_GUARD_STATE;SOURCE_CONSTANT_SORT_FORMER]);;
let SOURCE_SORT_GUARD_CONS = prove
 (`!env ci. source_sortGuardState env /\ source_constantSortGuard ci ==>
   source_sortGuardState(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_SORT_GUARD_STATE] THEN MESON_TAC[SOURCE_LOOKUP_FRESH_ENTRY]);;
let SOURCE_SORT_GUARD_SAME_CONSTS = prove
 (`!env out. env_consts out=env_consts env ==> (source_sortGuardState out <=> source_sortGuardState env)`,
  REWRITE_TAC[SOURCE_SORT_GUARD_STATE;ENV_FIND] THEN MESON_TAC[]);;
let SOURCE_SORT_GUARD_INSTALL_SUM_CTORS = prove
 (`!cs np env. source_sortGuardState env ==> source_sortGuardState(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_SORT_GUARD_CONS THEN
  ASM_REWRITE_TAC[SOURCE_CONSTANT_SORT_OTHER]);;
let SOURCE_SORT_GUARD_INSTALL_CTORS = prove
 (`!css np env. source_sortGuardState env ==> source_sortGuardState(source_consBlockCtors np css env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS] THEN ASM_MESON_TAC[SOURCE_SORT_GUARD_INSTALL_SUM_CTORS]);;
let SOURCE_SORT_GUARD_INSTALL_RECS = prove
 (`!rows find p i env. source_sortGuardState env ==> source_sortGuardState(source_consBlockRecsT find p i rows env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_SORT_GUARD_CONS THEN
  ASM_REWRITE_TAC[SOURCE_CONSTANT_SORT_OTHER]);;
let source_sort_capability_state_theorems=[
 "SOURCE_CONSTANT_SORT_FORMER",SOURCE_CONSTANT_SORT_FORMER;
 "SOURCE_CONSTANT_SORT_OTHER",SOURCE_CONSTANT_SORT_OTHER;
 "SOURCE_SORT_GUARD_EMPTY",SOURCE_SORT_GUARD_EMPTY;
 "SOURCE_SORT_GUARD_LOOKUP",SOURCE_SORT_GUARD_LOOKUP;
 "SOURCE_SORT_GUARD_CONS",SOURCE_SORT_GUARD_CONS;
 "SOURCE_SORT_GUARD_SAME_CONSTS",SOURCE_SORT_GUARD_SAME_CONSTS;
 "SOURCE_SORT_GUARD_INSTALL_SUM_CTORS",SOURCE_SORT_GUARD_INSTALL_SUM_CTORS;
 "SOURCE_SORT_GUARD_INSTALL_CTORS",SOURCE_SORT_GUARD_INSTALL_CTORS;
 "SOURCE_SORT_GUARD_INSTALL_RECS",SOURCE_SORT_GUARD_INSTALL_RECS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SORT CAPABILITY STATE VERIFIED] %s\n%!" name)source_sort_capability_state_theorems;;
