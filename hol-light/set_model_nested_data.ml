(* The data and frame-local clauses of SetModel/NestRec. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_nested_clause;;
let c_nest_clause_INDUCT,c_nest_clause_RECURSION=define_type
 "c_nest_clause = CNestClause num num (num->A) (F->(num->A)->num->A) (F->(num->A)->num->A->num->A list->bool) (num->num->A list->A)";;
let C_NC_LEVEL = new_recursive_definition c_nest_clause_RECURSION
 `!w k is op fit inj. c_ncLevel(CNestClause w k is op fit inj)=w`;;
let C_NC_WIDTH = new_recursive_definition c_nest_clause_RECURSION
 `!w k is op fit inj. c_ncWidth(CNestClause w k is op fit inj)=k`;;
let C_NC_INDICES = new_recursive_definition c_nest_clause_RECURSION
 `!w k is op fit inj. c_ncIndices(CNestClause w k is op fit inj)=is`;;
let C_NC_OP = new_recursive_definition c_nest_clause_RECURSION
 `!w k is op fit inj. c_ncOp(CNestClause w k is op fit inj)=op`;;
let C_NC_FIT = new_recursive_definition c_nest_clause_RECURSION
 `!w k is op fit inj. c_ncFit(CNestClause w k is op fit inj)=fit`;;
let C_NC_INJ = new_recursive_definition c_nest_clause_RECURSION
 `!w k is op fit inj. c_ncInj(CNestClause w k is op fit inj)=inj`;;
let C_NC_CARRIER = new_definition
 `c_ncCarrier (C:A set_core) cl rho =
  c_lfpTuple C(c_ncLevel cl)(c_ncWidth cl)(c_ncIndices cl)(c_ncOp cl rho)`;;
let C_NC_OK = new_definition
 `c_ncOk (C:A set_core) cl rho <=>
  c_sClause C(c_ncLevel cl)(c_ncWidth cl)(c_ncIndices cl)(c_ncOp cl rho)(c_ncFit cl rho)(c_ncInj cl)`;;
let C_NC_INJ_MEM = prove
 (`!C cl rho m idx j xs. SetTheoryCore(C:A set_core) /\ c_ncOk C cl rho /\
   m<c_ncWidth cl /\ c_mem C idx(c_ncIndices cl m) /\
   c_ncFit cl rho(c_ncCarrier C cl rho)m idx j xs ==>
   c_mem C(c_ncInj cl m j xs)(c_app C(c_ncCarrier C cl rho m)idx)`,
  REWRITE_TAC[C_NC_OK;C_NC_CARRIER] THEN MESON_TAC[C_SCLAUSE_INJ_MEM]);;
let C_NC_INDUCTION = prove
 (`!C cl rho P. SetTheoryCore(C:A set_core) /\ c_ncOk C cl rho /\
   (!m idx j xs. m<c_ncWidth cl /\ c_mem C idx(c_ncIndices cl m) /\
    c_ncFit cl rho(c_sepTuple C(c_ncLevel cl)(c_ncWidth cl)(c_ncIndices cl)(c_ncOp cl rho)P)m idx j xs
    ==> P m idx(c_ncInj cl m j xs)) ==>
   !m idx x. m<c_ncWidth cl /\ c_mem C idx(c_ncIndices cl m) /\
    c_mem C x(c_app C(c_ncCarrier C cl rho m)idx) ==> P m idx x`,
  REWRITE_TAC[C_NC_OK;C_NC_CARRIER] THEN MESON_TAC[C_SCLAUSE_INDUCTION]);;
let set_model_nested_data_theorems=[
 "C_NC_INJ_MEM",C_NC_INJ_MEM;
 "C_NC_INDUCTION",C_NC_INDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED DATA VERIFIED] %s\n%!" name)set_model_nested_data_theorems;;
