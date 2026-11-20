(* Parameter-varying accessibility of a selected group of actual least
   fixed-point coordinates. Joint constructor support is the induction
   premise; the resulting carrier support uses only outer occurrences. *)
open Set_model_param_support;;
open Set_model_param_items;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
let c_accJointGroup = new_definition
 `c_accJointGroup (C:A set_core) w k ids theta bound (hasp:P->O->bool) rp valid group <=>
   !p X m i x. valid p /\ c_inTupleSpace C w k(ids p)X /\ m<k /\ group m /\
    c_mem C i(ids p m) /\ c_mem C x(c_app C(theta p X m)i) ==>
    ?b g:A->O+(num#A#A). c_subset C b(bound p) /\
     (!j. c_mem C j b ==> c_parameterItem C k(ids p)hasp group p X(g j)) /\
     (!p' Y. rp p p' /\ valid p' /\ c_inTupleSpace C w k(ids p')Y /\
       (!j. c_mem C j b ==> c_parameterItem C k(ids p')hasp group p' Y(g j)) ==>
       c_mem C x(c_app C(theta p' Y m)i))`;;
let C_PARAMETER_LFP_STEP = prove
 (`!C w k ids theta bound hasp rp valid group p m i x.
   SetTheoryCore(C:A set_core) /\
   (!p p' m. rp p p' /\ group m ==> ids p m=ids p' m) /\
   (!p. valid p ==> (?l. c_isClosedTuple C w k(ids p)(theta p)l) /\
     c_monoTuple C w k(ids p)(theta p) /\ c_mapsTuple C w k(ids p)(theta p)) /\
   c_accJointGroup C w k ids theta bound(hasp:P->O->bool)rp valid group /\ valid p /\
   m<k /\ c_mem C i(ids p m) /\
   c_mem C x(c_app C(theta p
    (c_sepTuple C w k(ids p)(theta p)(c_parameterLfpSupport C w k ids theta bound hasp rp valid group p))m)i) ==>
   c_parameterLfpSupport C w k ids theta bound hasp rp valid group p m i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_parameterLfpSupport] THEN DISCH_TAC THEN
  UNDISCH_TAC `c_accJointGroup(C:A set_core)w k ids theta bound(hasp:P->O->bool)rp valid group` THEN
  REWRITE_TAC[c_accJointGroup] THEN DISCH_THEN(MP_TAC o SPECL[`p:P`;
    `c_sepTuple(C:A set_core)w k(ids p)(theta p)(c_parameterLfpSupport C w k ids theta bound(hasp:P->O->bool)rp valid group p)`;
    `m:num`;`i:A`;`x:A`]) THEN ASM_SIMP_TAC[C_SEPTUPLE_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`(X_CHOOSE_THEN `g:A->O+(num#A#A)` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC C_PARAMETER_SUPPORT_COMPOSE THEN
  MAP_EVERY EXISTS_TAC[`b:A`;
    `\j:A. \p':P. c_parameterItem(C:A set_core)k(ids p')(hasp:P->O->bool)group p'
      (c_lfpTuple C w k(ids p')(theta p'))(g j)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN MATCH_MP_TAC C_PARAMETER_ITEM_SUPPORT THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    X_GEN_TAC `p':P` THEN STRIP_TAC THEN
    SUBGOAL_THEN `c_mem(C:A set_core)i((ids:P->num->A)p' m)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(ids:P->num->A)p m=ids p' m` (fun th -> REWRITE_TAC[GSYM th]) THENL
       [ASM_MESON_TAC[];ASM_REWRITE_TAC[]];ALL_TAC] THEN
    MP_TAC(SPECL[`C:A set_core`;`w:num`;`k:num`;`(ids:P->num->A)p'`;
      `(theta:P->(num->A)->num->A)p'`;`m:num`;`i:A`]C_APP_LFPTUPLE_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
    ASM_MESON_TAC[C_LFPTUPLE_MEM]]);;
let C_LFPTUPLE_PARAMETER_SUPPORT = prove
 (`!C w k ids theta bound hasp rp valid group.
   SetTheoryCore(C:A set_core) /\
   (!p p' m. rp p p' /\ group m ==> ids p m=ids p' m) /\
   (!p. valid p ==> (?l. c_isClosedTuple C w k(ids p)(theta p)l) /\
     c_monoTuple C w k(ids p)(theta p) /\ c_mapsTuple C w k(ids p)(theta p)) /\
   c_accJointGroup C w k ids theta bound(hasp:P->O->bool)rp valid group ==>
   !p m i x. valid p /\ m<k /\ group m /\ c_mem C i(ids p m) /\
    c_mem C x(c_app C(c_lfpTuple C w k(ids p)(theta p)m)i) ==>
   c_parameterSupport C(bound p)hasp rp valid p
    (\p'. c_mem C x(c_app C(c_lfpTuple C w k(ids p')(theta p')m)i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:P` THEN
  SUBGOAL_THEN `valid(p:P) ==>
    !m i x. m<k /\ c_mem(C:A set_core)i(ids p m) /\
    c_mem C x(c_app C(c_lfpTuple C w k(ids p)(theta p)m)i) ==>
    c_parameterLfpSupport C w k ids theta bound(hasp:P->O->bool)rp valid group p m i x` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC C_LFPTUPLE_INDUCTION THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[];ASM_MESON_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_PARAMETER_LFP_STEP THEN ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[c_parameterLfpSupport]]);;
let set_model_param_access_theorems=[
 "C_PARAMETER_LFP_STEP",C_PARAMETER_LFP_STEP;
 "C_LFPTUPLE_PARAMETER_SUPPORT",C_LFPTUPLE_PARAMETER_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[PARAMETER ACCESS VERIFIED] %s\n%!" name)set_model_param_access_theorems;;
