(* Joint support items retain an outer parameter occurrence or one actual
   indexed tuple coordinate. The separated least-fixed-point predicate
   supplies recursive support for the latter. *)
open Set_model_param_support;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
let c_parameterItem = new_definition
 `c_parameterItem (C:A set_core) k ids (hasp:P->O->bool) group p X item <=>
   match item with INL ob -> hasp p ob | INR t -> group(FST t) /\ c_inTup C k ids X t`;;
let c_parameterLfpSupport = new_definition
 `c_parameterLfpSupport (C:A set_core) w k ids theta bound (hasp:P->O->bool) rp valid group p m i x <=>
   group m ==> c_parameterSupport C(bound p)hasp rp valid p
     (\p'. c_mem C x(c_app C(c_lfpTuple C w k(ids p')(theta p')m)i))`;;
let C_PARAMETER_ITEM_LEFT = prove
 (`!C k ids hasp group p X ob.
   c_parameterItem(C:A set_core)k ids(hasp:P->O->bool)group p X(INL ob) <=> hasp p ob`,
  REWRITE_TAC[c_parameterItem]);;
let C_PARAMETER_ITEM_RIGHT = prove
 (`!C k ids hasp group p X t.
   c_parameterItem(C:A set_core)k ids(hasp:P->O->bool)group p X(INR t) <=>
   group(FST t) /\ c_inTup C k ids X t`,
  REWRITE_TAC[c_parameterItem]);;
let C_PARAMETER_ITEM_SUPPORT = prove
 (`!C w k ids theta bound hasp rp valid group p item.
   SetTheoryCore(C:A set_core) /\
   (!p p' m. rp p p' /\ group m ==> ids p m=ids p' m) /\
   c_parameterItem C k(ids p)(hasp:P->O->bool)group p
    (c_sepTuple C w k(ids p)(theta p)(c_parameterLfpSupport C w k ids theta bound hasp rp valid group p))item ==>
   c_parameterSupport C(bound p)hasp rp valid p
    (\p'. c_parameterItem C k(ids p')hasp group p'(c_lfpTuple C w k(ids p')(theta p'))item)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `item:O+(num#A#A)`(cases "sum")) THENL
   [REWRITE_TAC[C_PARAMETER_ITEM_LEFT] THEN STRIP_TAC THEN
    MATCH_MP_TAC C_PARAMETER_SUPPORT_SINGLE THEN EXISTS_TAC `a:O` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[C_PARAMETER_ITEM_RIGHT;c_inTup] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`C:A set_core`;`w:num`;`k:num`;`(ids:P->num->A)p`;`(theta:P->(num->A)->num->A)p`;
      `c_parameterLfpSupport(C:A set_core)w k ids theta bound(hasp:P->O->bool)rp valid group p`;
      `FST(a:num#A#A)`;`FST(SND(a:num#A#A))`;`SND(SND(a:num#A#A))`] C_MEM_APP_SEPTUPLE_IMP) THEN
    ASM_REWRITE_TAC[c_parameterLfpSupport;c_parameterSupport] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `b:A`(X_CHOOSE_THEN `g:A->O` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC[`b:A`;`g:A->O`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p':P` THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(ids:P->num->A)p(FST(a:num#A#A))=ids p'(FST a)` (fun th -> REWRITE_TAC[GSYM th]) THENL
       [ASM_MESON_TAC[];ASM_REWRITE_TAC[]];
      ASM_MESON_TAC[]]]);;
let set_model_param_items_theorems=[
 "C_PARAMETER_ITEM_LEFT",C_PARAMETER_ITEM_LEFT;
 "C_PARAMETER_ITEM_RIGHT",C_PARAMETER_ITEM_RIGHT;
 "C_PARAMETER_ITEM_SUPPORT",C_PARAMETER_ITEM_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[PARAMETER ITEMS VERIFIED] %s\n%!" name)set_model_param_items_theorems;;
