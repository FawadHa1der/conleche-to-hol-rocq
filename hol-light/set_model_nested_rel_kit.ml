(* SetModel/NestRec's admissible-frame contract. In particular, calls retain
   their own/parameter/deeper origin; carrier inclusion alone is insufficient. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_nested_data;;
open Set_model_nested_kit;;
let C_NEST_REL_GOOD = new_definition
 `c_nestRelGood (C:A set_core) cl (fr:num->F) (rel:num->num->A->A->A->bool) P b m idx y <=>
   c_mem C y(c_app C(c_ncCarrier C(cl b)(fr b)m)idx) /\ (!u. rel b m idx y u ==> P u)`;;
let C_NEST_REL_KIT = new_definition
 `c_nestRelKit (C:A set_core) count cl (fr:num->F) dp D Adm pred rel <=>
   (!b. b<count ==> dp b<D) /\
   (!b G rho. b<count /\ Adm b G rho ==> c_ncOk C(cl b)rho) /\
   (!b G rho Y m idx j xs. b<count /\
     (!b' m' idx' y. G b' m' idx' y ==> c_mem C y(c_app C(c_ncCarrier C(cl b')(fr b')m')idx')) /\
     Adm b G rho /\ c_inTupleSpace C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))Y /\
     c_tupleLe C(c_ncWidth(cl b))(c_ncIndices(cl b))Y(c_ncCarrier C(cl b)(fr b)) /\
     m<c_ncWidth(cl b) /\ c_ncFit(cl b)rho Y m idx j xs ==>
     c_ncFit(cl b)(fr b)(c_ncCarrier C(cl b)(fr b))m idx j xs) /\
   (!b G rho Y m idx j xs caller u. b<count /\ Adm b G rho /\
     c_inTupleSpace C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))Y /\
     m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\ c_ncFit(cl b)rho Y m idx j xs /\
     rel b m idx(c_ncInj(cl b)m j xs)caller /\ c_mem C u(pred b m idx j xs caller) ==>
     ?b' m' idx' y. b'<count /\ m'<c_ncWidth(cl b') /\ c_mem C idx'(c_ncIndices(cl b')m') /\
       rel b' m' idx' y u /\
       ((b'=b /\ c_mem C y(c_app C(Y m')idx')) \/ G b' m' idx' y \/
        (dp b<dp b' /\ ?rho'. Adm b'(c_nestAddOwn C G b(c_ncWidth(cl b))(c_ncIndices(cl b))Y)rho' /\
         c_mem C y(c_app C(c_ncCarrier C(cl b')rho' m')idx')))) /\
   (!b G. b<count /\
     (!b' m idx y. b'<count /\ dp b'<dp b /\ m<c_ncWidth(cl b') /\
       c_mem C idx(c_ncIndices(cl b')m) /\ c_mem C y(c_app C(c_ncCarrier C(cl b')(fr b')m)idx) ==>
       G b' m idx y) ==> Adm b G(fr b))`;;
let C_NEST_REL_KIT_TRUE = prove
 (`!C count cl fr dp D Adm pred rel b. c_nestRelKit (C:A set_core) count cl (fr:num->F) dp D Adm pred rel /\ b<count ==>
   c_ncOk C(cl b)(fr b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_NEST_REL_KIT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Adm:num->(num->num->A->A->bool)->F->bool)b(\b' m idx y. T)(fr b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
let C_NEST_REL_SEP_GOOD = prove
 (`!C cl fr rel P b rho m idx y. SetTheoryCore(C:A set_core) /\ c_mem C idx(c_ncIndices(cl b)m) /\
   c_mem C y(c_app C(c_sepTuple C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))(c_ncOp(cl b)rho)
    (c_nestRelGood C cl (fr:num->F) rel P b)m)idx) ==> c_nestRelGood C cl fr rel P b m idx y`,
  MESON_TAC[C_MEM_APP_SEPTUPLE_IMP]);;
let C_NEST_REL_SEP_TRUE_LE = prove
 (`!C cl fr rel P b rho. SetTheoryCore(C:A set_core) ==>
   c_tupleLe C(c_ncWidth(cl b))(c_ncIndices(cl b))
    (c_sepTuple C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))(c_ncOp(cl b)rho)
     (c_nestRelGood C cl (fr:num->F) rel P b))(c_ncCarrier C(cl b)(fr b))`,
  REWRITE_TAC[c_tupleLe;c_famLe;c_subset] THEN MESON_TAC[C_NEST_REL_SEP_GOOD;C_NEST_REL_GOOD]);;
let C_NEST_REL_ADD_OWN_GOOD = prove
 (`!C cl fr rel P G b rho.
   SetTheoryCore(C:A set_core) /\ (!b' m idx y. G b' m idx y ==> c_nestRelGood C cl (fr:num->F) rel P b' m idx y) ==>
   !b' m idx y. c_nestAddOwn C G b(c_ncWidth(cl b))(c_ncIndices(cl b))
    (c_sepTuple C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))(c_ncOp(cl b)rho)
     (c_nestRelGood C cl fr rel P b))b' m idx y ==> c_nestRelGood C cl fr rel P b' m idx y`,
  REWRITE_TAC[C_NEST_ADD_OWN] THEN MESON_TAC[C_NEST_REL_SEP_GOOD]);;
let set_model_nested_rel_kit_theorems=[
 "C_NEST_REL_KIT_TRUE",C_NEST_REL_KIT_TRUE;
 "C_NEST_REL_SEP_GOOD",C_NEST_REL_SEP_GOOD;
 "C_NEST_REL_SEP_TRUE_LE",C_NEST_REL_SEP_TRUE_LE;
 "C_NEST_REL_ADD_OWN_GOOD",C_NEST_REL_ADD_OWN_GOOD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED REL KIT VERIFIED] %s\n%!" name)set_model_nested_rel_kit_theorems;;
