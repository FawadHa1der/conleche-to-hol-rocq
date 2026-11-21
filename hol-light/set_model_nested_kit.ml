(* SetModel/NestRec's admissible-frame contract. In particular, calls retain
   their own/parameter/deeper origin; carrier inclusion alone is insufficient. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_nested_data;;
let C_NEST_ADD_OWN = new_definition
 `c_nestAddOwn (C:A set_core) G (b:num) k is Y b' m idx y <=>
   G b' m idx y \/ (b'=b /\ m<k /\ c_mem C idx(is m) /\ c_mem C y(c_app C(Y m)idx))`;;
let C_NEST_GOOD = new_definition
 `c_nestGood (C:A set_core) cl (fr:num->F) (enc:num->num->A->A->A) P b m idx y <=>
   c_mem C y(c_app C(c_ncCarrier C(cl b)(fr b)m)idx) /\ P(enc b m idx y)`;;
let C_NEST_KIT = new_definition
 `c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc <=>
   (!b. b<count ==> dp b<D) /\
   (!b G rho. b<count /\ Adm b G rho ==> c_ncOk C(cl b)rho) /\
   (!b G rho Y m idx j xs. b<count /\
     (!b' m' idx' y. G b' m' idx' y ==> c_mem C y(c_app C(c_ncCarrier C(cl b')(fr b')m')idx')) /\
     Adm b G rho /\ c_inTupleSpace C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))Y /\
     c_tupleLe C(c_ncWidth(cl b))(c_ncIndices(cl b))Y(c_ncCarrier C(cl b)(fr b)) /\
     m<c_ncWidth(cl b) /\ c_ncFit(cl b)rho Y m idx j xs ==>
     c_ncFit(cl b)(fr b)(c_ncCarrier C(cl b)(fr b))m idx j xs) /\
   (!b G rho Y m idx j xs u. b<count /\ Adm b G rho /\
     c_inTupleSpace C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))Y /\
     m<c_ncWidth(cl b) /\ c_mem C idx(c_ncIndices(cl b)m) /\ c_ncFit(cl b)rho Y m idx j xs /\
     c_mem C u(pred b m idx j xs) ==>
     ?b' m' idx' y. b'<count /\ m'<c_ncWidth(cl b') /\ c_mem C idx'(c_ncIndices(cl b')m') /\
       u=enc b' m' idx' y /\
       ((b'=b /\ c_mem C y(c_app C(Y m')idx')) \/ G b' m' idx' y \/
        (dp b<dp b' /\ ?rho'. Adm b'(c_nestAddOwn C G b(c_ncWidth(cl b))(c_ncIndices(cl b))Y)rho' /\
         c_mem C y(c_app C(c_ncCarrier C(cl b')rho' m')idx')))) /\
   (!b G. b<count /\
     (!b' m idx y. b'<count /\ dp b'<dp b /\ m<c_ncWidth(cl b') /\
       c_mem C idx(c_ncIndices(cl b')m) /\ c_mem C y(c_app C(c_ncCarrier C(cl b')(fr b')m)idx) ==>
       G b' m idx y) ==> Adm b G(fr b))`;;
let C_NEST_KIT_TRUE = prove
 (`!C count cl fr dp D Adm pred enc b. c_nestKit (C:A set_core) count cl (fr:num->F) dp D Adm pred enc /\ b<count ==>
   c_ncOk C(cl b)(fr b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_NEST_KIT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Adm:num->(num->num->A->A->bool)->F->bool)b(\b' m idx y. T)(fr b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
let C_NEST_SEP_GOOD = prove
 (`!C cl fr enc P b rho m idx y. SetTheoryCore(C:A set_core) /\ c_mem C idx(c_ncIndices(cl b)m) /\
   c_mem C y(c_app C(c_sepTuple C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))(c_ncOp(cl b)rho)
    (c_nestGood C cl (fr:num->F) enc P b)m)idx) ==> c_nestGood C cl fr enc P b m idx y`,
  MESON_TAC[C_MEM_APP_SEPTUPLE_IMP]);;
let C_NEST_SEP_TRUE_LE = prove
 (`!C cl fr enc P b rho. SetTheoryCore(C:A set_core) ==>
   c_tupleLe C(c_ncWidth(cl b))(c_ncIndices(cl b))
    (c_sepTuple C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))(c_ncOp(cl b)rho)
     (c_nestGood C cl (fr:num->F) enc P b))(c_ncCarrier C(cl b)(fr b))`,
  REWRITE_TAC[c_tupleLe;c_famLe;c_subset] THEN MESON_TAC[C_NEST_SEP_GOOD;C_NEST_GOOD]);;
let C_NEST_ADD_OWN_GOOD = prove
 (`!C cl fr enc P G b rho.
   SetTheoryCore(C:A set_core) /\ (!b' m idx y. G b' m idx y ==> c_nestGood C cl (fr:num->F) enc P b' m idx y) ==>
   !b' m idx y. c_nestAddOwn C G b(c_ncWidth(cl b))(c_ncIndices(cl b))
    (c_sepTuple C(c_ncLevel(cl b))(c_ncWidth(cl b))(c_ncIndices(cl b))(c_ncOp(cl b)rho)
     (c_nestGood C cl fr enc P b))b' m idx y ==> c_nestGood C cl fr enc P b' m idx y`,
  REWRITE_TAC[C_NEST_ADD_OWN] THEN MESON_TAC[C_NEST_SEP_GOOD]);;
let set_model_nested_kit_theorems=[
 "C_NEST_KIT_TRUE",C_NEST_KIT_TRUE;
 "C_NEST_SEP_GOOD",C_NEST_SEP_GOOD;
 "C_NEST_SEP_TRUE_LE",C_NEST_SEP_TRUE_LE;
 "C_NEST_ADD_OWN_GOOD",C_NEST_ADD_OWN_GOOD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SET MODEL NESTED KIT VERIFIED] %s\n%!" name)set_model_nested_kit_theorems;;
